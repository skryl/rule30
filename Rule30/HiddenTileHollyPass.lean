import Rule30.HiddenTileHollyPrime

/-! The eight arrivals use the same ray and start time for
the receiver. The western continuation is unconstrained. -/
namespace Rule30.HiddenTile.Holly.Home
open Ivy (secure reached)
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)
open Fir (view)

def date (n : Nat) := 351+10*n
def rail (n : Nat) : Int := -407-9*↑n
def wait (i : Value) := 9*i.val
def size (i : Value) := 2*i.val+2
def sample (x : Row) (n : Nat) := view (frame x (date n)) (rail n-426)
def Corridor (x : Row) (n : Nat) (i : Value) :=
  40≤n ∧ ∃y,Trigger y i ∧ ∀j,rail n-2≤j → x j=y j
def cover (i : Value) : Nat := [2,8,35,141,565,2260,9043,36174][i.val]!
def Contact (x : Row) (i : Value) :=
  (∀t,t<wait i → ∀j,426≤j → j<428 → frame x t j=bit (93+11*↑t+(j-426))) ∧
  Strip (frame x (wait i)) 426 (size i) (cover i)

variable {x : Row} {i : Value} {n t : Nat} {j : Int}

theorem travel (i : Value) (n : Nat) :
    date n+wait i=tick i+10*(n+extra i) ∧
    gap i-3-9*↑(n+extra i:Nat)=rail n+2*↑i.val-3 := by
  have := times i
  unfold date wait rail
  omega

theorem Corridor.early (h : Corridor x n i) (l : t<date n+wait i)
    (a : rail n-2≤j) (b : j<rail n+2*i.val) :
    frame x t j=stock (99+t) j := by
  obtain ⟨q,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  by_cases u : t<tick i
  · rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ z
    have := times i
    have v := i.isLt
    change i.val<8 at v
    unfold rail at b
    rw [g.1 _ (by omega),low,if_pos (by omega)]
  have w := travel i n
  have r := secure g.begins (n+extra i) (t-tick i) (by omega) j (by omega)
  rwa [←Ruler.add,show tick i+(t-tick i)=t by omega,show 99+tick i+(t-tick i)=99+t by omega] at r

theorem Corridor.final (h : Corridor x n i)
    (a : rail n-2≤j) (b : j≤rail n+2*i.val+1) :
    frame x (date n+wait i) j=
      if j=rail n+2*i.val then false else stock (99+(date n+wait i)) j := by
  obtain ⟨_,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  have w := travel i n
  have z := reached (g.begins.right (n+extra i)).1 j (by omega)
  rwa [←Ruler.add,←w.1,Nat.add_assoc,←w.1,w.2,show rail n+2*i.val-3+3=rail n+2*i.val by omega] at z

theorem Corridor.fence (h : Corridor x n i) (l : t≤date n)
    (a : rail n-2≤j) (b : j<rail n) : frame x t j=stock (99+t) j := by
  by_cases u : t<date n+wait i
  · exact h.early u a (by omega)
  rw [show t=date n+wait i by omega,h.final a (by omega),if_neg (by omega)]

theorem frameView (x : Row) (a j : Int) (t : Nat) :
    frame (view x a) t j=frame x t (a+j) := by
  rw [frame,Fir.view_run,view,frame,Int.add_assoc]

private theorem contactBits : ∀i : Value,∀r : Fin 16,r.val<size i →
    (if r.val=2*i.val then false else bit (93+11*↑(wait i)+r.val))=
      (cover i).testBit r.val := by decide +kernel

theorem Corridor.contact (h : Corridor x n i) : Contact (sample x n) i := by
  constructor
  · intro t l j a b
    rw [sample,frameView,←Ruler.add,h.early (by omega) (by omega)
      (by unfold wait at l;omega),stock]
    exact bit.same (by unfold rail date;omega)
  intro r l
  have f := i.isLt
  change i.val<8 at f
  rw [sample,frameView,←Ruler.add,h.final (by omega) (by unfold size at l;omega),
    stock,bit.same (j:=93+11*↑(wait i)+r) (by unfold rail date;omega)]
  simp only [show rail n-426+(426+↑r)=rail n+2*i.val ↔ r=2*i.val by omega]
  exact contactBits i ⟨r,by unfold size at l;omega⟩ l

end Rule30.HiddenTile.Holly.Home

namespace Rule30.HiddenTile.Holly.Home

/-- One western arrangement launches every register value. All
eight possible contacts use the very same moving coordinate. -/
theorem delivered {x y : Row} {i : Value} {n : Nat}
    (l : 40≤n) (p : ∀j,rail n-2≤j → j<0 → y j=low j)
    (g : Packet x (Launch y) i) : Contact (sample (start x) n) (label i) := by
  have h := launch g
  apply Corridor.contact
  refine ⟨l,fun j => if j<rail n-2 then low j else start x j,⟨?_,?_⟩,?_⟩
  · intro j r
    dsimp only
    split
    · rfl
    · exact (h.1 _ r).trans (p _ (by omega) r)
  · intro k r
    dsimp only
    rw [if_neg (by unfold rail;omega)]
    exact h.2 k r
  intro j u
  exact (if_neg (by omega)).symm

theorem distinct (i k : Value) (e : label i=label k) : i=k := by
  rw [←restored i,←restored k,e]

end Rule30.HiddenTile.Holly.Home
