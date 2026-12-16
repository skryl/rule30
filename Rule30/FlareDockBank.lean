import Rule30.FlareDockWall

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

/-- Secondary sensor at one tick's delay. Equivalently, a fixed
three-bit Boolean test on the command row. -/
def look (x : Row) (p : Int) := run x 1 (p+107)
def visit (x : Row) (p : Int) := x p || !look x p
def bank (m : Nat) (v : Bool) (j : Nat) := run (launch m v) (tickAt j)
def rank (m : Nat) (v : Bool) (j : Nat) := if v then slot m-j else slot m

structure Profile (x : Row) (k : Nat) (v : Bool) : Prop where
  before : ∀ i≤k, x (outward i)=false ∧ look x (outward i)=true
  value : x (point k)=v
  mark : visit x (point k)=true

variable {x : Row} {k l m n j : Nat} {v w : Bool}

theorem offset (i : Nat) : outward (i+1)=point i := by
  unfold outward point base;omega

theorem Profile.first (h : Profile x k v) (u : l<k) : visit x (point l)=false := by
  obtain ⟨a,b⟩ := h.before (l+1) u
  rw [visit,←offset,a,b];rfl

theorem Profile.unique (h : Profile x k v) (g : Profile x l w) : k=l ∧ v=w := by
  rcases Nat.lt_trichotomy k l with u|rfl|u
  · exact False.elim (Bool.noConfusion (h.mark.symm.trans (g.first u)))
  · exact ⟨rfl,h.value.symm.trans g.value⟩
  exact False.elim (Bool.noConfusion (g.mark.symm.trans (h.first u)))

theorem quietProfile (m j : Nat) : Profile (bank m false j) (slot m) false := by
  have l : point (slot m)<edge m := by rw [distance];omega
  have low : bank m false j (point (slot m))=false := by
    rw [bank,westOf _ _ l,same (j:=59) (by unfold point base tickAt;omega)]
    decide
  refine ⟨?_,low,?_⟩
  · intro i a
    have g : outward i+107<edge m := by rw [distance];unfold outward point base;omega
    rw [look,bank,←run_add,westOf _ _ (by omega),westOf _ _ g,
      same (j:=59) (by unfold outward tickAt;omega),
      same (i:=38+(outward i+107)+39*↑(tickAt j+1)) (j:=62) (by unfold outward tickAt;omega)]
    decide
  rw [visit,low,look,bank,←run_add,show point (slot m)+107=edge m+5 by rw [distance];omega,
    boundary]
  rfl

theorem pulseProfile (h : j≤slot m) :
    Profile (bank m true j) (slot m-j) true := by
  have r := packetAt m j h
  have b := Cut.baseRun r.1 1
  refine ⟨?_,r.2,?_⟩
  · intro i a
    have g : outward i+107<point (slot m-j)-↑(1:Nat) := by
      unfold outward point base;omega
    rw [look,bank,r.1 _ (by omega),b _ g,
      same (j:=59) (by unfold outward point base;omega),
      same (i:=59+38*↑(1:Nat)+(outward i+107-(point (slot m-j)-↑(1:Nat))))
        (j:=62) (by unfold outward point base;omega)]
    decide
  rw [visit,bank,r.2,Bool.true_or]

theorem profile (m j : Nat) (v : Bool) (h : v=true → j≤slot m) :
    Profile (bank m v j) (rank m v j) v := by
  cases v
  · exact quietProfile m j
  exact pulseProfile (h rfl)

theorem unique (a : v=true → j≤slot m) (b : w=true → j≤slot n)
    (e : bank m v j=bank n w j) : m=n ∧ v=w := by
  have h := profile m j v a
  rw [e] at h
  obtain ⟨l,rfl⟩ := h.unique (profile n j w b)
  refine ⟨?_,rfl⟩
  cases v <;> simp [rank,slot] at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
