import Proof.GolayCutBoard

/-! EXP-088. Occurrences of unit ends are leaves. A leaf records its
original vertex, so different occurrences there have the same paint.
A fork has a realizable cut in the original net. -/
namespace Phase2M.Coverage
open Golay Bound Bound.Short

inductive Limb
  | tip (x : V)
  | fork (a b : Limb)

def Limb.size : Limb → Nat
  | .tip _ => 1
  | .fork a b => a.size + b.size

def Limb.marks : Limb → V → Nat
  | .tip x => fun j => hit x j
  | .fork a b => fun j => a.marks j + b.marks j

def leaves (s : List Limb) := sum s Limb.size
def bag (s : List Limb) (j : V) := sum s (fun a => a.marks j)

def Shown (g : Net) (n : Nat) (c : V → Nat) := ∃ f : Paint, cut (zeros g) f ≤ n ∧
  ∀ j, c j = if f j then deg (ones g) j else 0

inductive LegalArm (g : Net) : Limb → Prop where
  | tip (x) : LegalArm g (.tip x)
  | fork {a b} : LegalArm g a → LegalArm g b →
      Shown g 1 (Limb.fork a b).marks → LegalArm g (.fork a b)

theorem positive (x : Limb) : 0 < x.size := by
  induction x <;> simp only [Limb.size] <;> omega

theorem enough (s : List Limb) : s.length ≤ leaves s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := positive x
    simp only [leaves,sum_cons,List.length_cons] at *
    omega

theorem cut_xor (a : Net) (f h : Paint) :
    cut a (fun x => f x ^^ h x) ≤ cut a f + cut a h := by
  unfold cut
  rw [← linear]
  apply sum_le
  intro e _
  dsimp only
  cases f e.u <;> cases f e.v <;> cases h e.u <;> cases h e.v <;> decide

theorem complement {g : Net} {a b c : Limb}
    (w : Shown g 0 (bag [a,b,c])) (k : Shown g 1 a.marks) :
    Shown g 1 (Limb.fork b c).marks := by
  obtain ⟨f,z,m⟩ := w
  obtain ⟨h,t,n⟩ := k
  refine ⟨fun x => f x ^^ h x,by have := cut_xor (zeros g) f h; omega,?_⟩
  intro j
  have q := m j
  have r := n j
  cases u : f j <;> cases v : h j <;>
    simp [bag,Limb.marks,u,v] at q r ⊢ <;> omega

def Centered (s : List Limb) := ∀ a ∈ s, 2 * a.size ≤ leaves s

structure Root (g : Net) (s : List Limb) : Prop where
  arms : ∀ a ∈ s, LegalArm g a
  whole : Shown g 0 (bag s)
  count : s.length = 3 ∨ (s.length = 2 ∧ leaves s = 2)

theorem rotate {g : Net} {a b c : Limb} (r : Root g [a,b,c]) (big : b.size+c.size < a.size) :
    ∃ u : List Limb, Root g u ∧ bag u = bag [a,b,c] ∧ leaves u = leaves [a,b,c] ∧
      ∀ t ∈ u, t.size < a.size := by
  have hb := r.arms b (by simp)
  have hc := r.arms c (by simp)
  cases h : a with
  | tip x => have := positive b; rw [h,Limb.size] at big; omega
  | fork x y =>
    subst a
    have hx := positive x
    have hy := positive y
    have good := r.arms _ List.mem_cons_self
    cases good with
    | fork lx ly shown =>
      have new := LegalArm.fork hb hc (complement r.whole shown)
      have same : bag [x,y,.fork b c] = bag [.fork x y,b,c] := by
        funext j
        simp [bag,Limb.marks,Nat.add_assoc]
      refine ⟨[x,y,.fork b c],⟨?_,by rw [same]; exact r.whole,.inl rfl⟩,same,?_,?_⟩
      · simp [lx,ly,new]
      · simp [leaves,Limb.size,Nat.add_assoc]
      · simp [Limb.size] at big ⊢
        omega

theorem double {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a,b] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have z : t = [] := by simpa using h
      exact ⟨a,b,by rw [z]⟩

theorem center {g : Net} {s : List Limb} (r : Root g s) :
    ∃ u, Root g u ∧ Centered u ∧ bag u = bag s ∧ leaves u = leaves s := by
  classical
  suffices ∀ n, ∀ l, Root g l → (∀ a ∈ l, a.size < n) →
      ∃ u, Root g u ∧ Centered u ∧ bag u = bag l ∧ leaves u = leaves l by
    apply this (leaves s+1) s r
    intro a ha
    exact Nat.lt_succ_of_le (single_term ha Limb.size)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl upper
    by_cases mid : Centered l
    · exact ⟨l,hl,mid,rfl,rfl⟩
    obtain ⟨a,ha,large⟩ : ∃ a ∈ l, leaves l < 2*a.size := by
      apply Classical.byContradiction
      intro bad
      exact mid fun a ha => Nat.le_of_not_gt fun q => bad ⟨a,ha,q⟩
    have p := List.perm_cons_erase ha
    have eq (u v : List Limb) (P : u.Perm v) : bag u = bag v := funext fun _ => sum_perm P _
    have len := p.length_eq
    have count := sum_perm p Limb.size
    have ge := enough (l.erase a)
    unfold leaves at ge large
    rw [List.length_cons] at len
    rw [sum_cons] at count
    have ar : l.length = 3 := by
      rcases hl.count with h|⟨_,b⟩
      · exact h
      · unfold leaves at b; omega
    obtain ⟨b,c,e⟩ := double (l:=l.erase a) (by omega)
    rw [e] at p count
    have hroot : Root g [a,b,c] := ⟨fun _ h => hl.arms _ (p.mem_iff.mpr h),
      by rw [← eq _ _ p]; exact hl.whole,.inl rfl⟩
    have small : b.size+c.size < a.size := by simp at count; omega
    obtain ⟨u,hu,t,w,v⟩ := rotate hroot small
    obtain ⟨z,hz,midz,mz,lz⟩ := ih a.size (upper a ha) u hu v
    exact ⟨z,hz,midz,mz.trans (t.trans (eq _ _ p).symm),
      lz.trans (w.trans (sum_perm p Limb.size).symm)⟩

end Phase2M.Coverage
