import Rule30.BobbinTallyShift

/-! Repeat the test for population k exactly k times. The number of
successful tests recovers the population, with no arithmetic in
the circuit itself. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def list : Nat → Index
  | 0 => []
  | n+1 => list n++List.replicate (n+1) (n+1)

def votes (m : Nat) (v : Index) := v.map (fun k => decide (m=k))
def near (r : Nat) (v : Index) := ∀k∈v,k≤r

def offset (r i : Nat) := (r+3)*i
def loc (r i k : Nat) := 5*(offset r i+r+k)+3

def sites (r i : Nat) : Index → Index
  | [] => []
  | k::ks => loc r i k::sites r (i+1) ks

theorem copiesTotal (n : Nat) (b : Bool) :
    total (List.replicate n b)=if b then n else 0 := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,total,ih]
    cases b <;> simp <;> omega

theorem sizeVotes (v : Index) (m : Nat) : (votes m v).length=v.length := List.length_map _

theorem count (n m : Nat) :
    total (votes m (list n))=if m≤n then m else 0 := by
  induction n with
  | zero =>
    rw [show votes m (list 0)=[] from rfl,total]
    split <;> omega
  | succ n ih =>
    rw [list,votes,List.map_append,combine,List.map_replicate,copiesTotal,←votes,ih]
    by_cases h : m=n+1
    · subst m;simp
    simp only [decide_eq_true_eq,h,↓reduceIte]
    split <;> split <;> omega

theorem small {r n : Nat} (h : n≤r) : near r (list n) := by
  induction n with
  | zero => intro i m;contradiction
  | succ n ih =>
    intro i m
    rw [list,List.mem_append] at m
    rcases m with q|q
    · exact ih (by omega) _ q
    rw [List.mem_replicate.mp q |>.2]
    exact h

theorem long (n : Nat) : n≤(list n).length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n _ =>
    rw [list,List.length_append,List.length_replicate]
    omega

theorem offsetNext (r i : Nat) : offset r (i+1)=offset r i+(r+3) := Nat.mul_succ _ _

theorem offsetSum (r i k : Nat) : offset r (i+k)=offset r i+offset r k := Nat.mul_add _ _ _

theorem least {r i j : Nat} {v : Index} (h : j∈sites r i v) :
    loc r i 0≤j := by
  induction v generalizing i with
  | nil => contradiction
  | cons k v ih =>
    rw [sites,List.mem_cons] at h
    rcases h with rfl|m
    · unfold loc;omega
    have e := ih m
    unfold loc at e ⊢
    rw [offsetNext] at e
    omega

theorem ordered {r : Nat} {v : Index} (h : near r v) (i : Nat) : clean (sites r i v) := by
  induction v generalizing i with
  | nil => trivial
  | cons k v ih =>
    have l := h k (by simp)
    refine ⟨⟨_,rfl⟩,?_,ih (fun a p => h a (List.mem_cons_of_mem _ p)) _⟩
    intro z
    have e := least (r:=r) (i:=i+1) (v:=v) z
    unfold loc at e
    rw [offsetNext] at e
    omega

theorem lower {r n : Nat} (h : n≤r) :
    clean (loc r 0 0::sites r (1+n) (list n)) := by
  refine ⟨⟨_,rfl⟩,?_,ordered (small h) _⟩
  intro z
  have e := least z
  unfold loc at e
  rw [offsetSum] at e
  unfold offset at e
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Tally
