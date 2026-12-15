import Rule30.HiddenTileIvyCoast

/-! The four arrivals use the same ray and start time for
the receiver. The western continuation is unconstrained. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)
open Fir (view)

def date (n : Nat) := 179+10*n
def rail (n : Nat) : Int := -190-9*↑n
def wait (i : Slot) := 9*i.val
def size (i : Slot) := 2*i.val+2
def sample (x : Row) (n : Nat) := view (frame x (date n)) (rail n-242)
def Corridor (x : Row) (n : Nat) (i : Slot) :=
  24≤n ∧ ∃y,Trigger y i ∧ ∀j,rail n-2≤j → x j=y j
def cover (i : Slot) : Nat := [2,8,35,141][i.val]!
def Contact (x : Row) (i : Slot) :=
  (∀t,t<wait i → ∀j,242≤j → j<244 → frame x t j=bit (93+11*↑t+(j-242))) ∧
  Strip (frame x (wait i)) 242 (size i) (cover i)

variable {x : Row} {i : Slot} {n t : Nat} {j : Int}

theorem travel (i : Slot) (n : Nat) :
    date n+wait i=tick i+10*(n+extra i) ∧
    gap i-3-9*↑(n+extra i:Nat)=rail n+2*↑i.val-3 := by
  have := times i
  unfold date wait rail
  omega

theorem Corridor.early (h : Corridor x n i) (l : t<date n+wait i)
    (a : rail n-2≤j) (b : j<rail n+2*i.val) :
    frame x t j=stock (86+t) j := by
  obtain ⟨q,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  by_cases u : t<tick i
  · rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ z
    have := times i
    have v := i.isLt
    change i.val<4 at v
    unfold rail at b
    rw [g.1 _ (by omega),low,if_pos (by omega)]
  have w := travel i n
  have r := secure g.begins (n+extra i) (t-tick i) (by omega) j (by omega)
  rwa [←Ruler.add,show tick i+(t-tick i)=t by omega,show 86+tick i+(t-tick i)=86+t by omega] at r

theorem Corridor.final (h : Corridor x n i)
    (a : rail n-2≤j) (b : j≤rail n+2*i.val+1) :
    frame x (date n+wait i) j=
      if j=rail n+2*i.val then false else stock (86+(date n+wait i)) j := by
  obtain ⟨_,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  have w := travel i n
  have z := reached (g.begins.right (n+extra i)).1 j (by omega)
  rwa [←Ruler.add,←w.1,Nat.add_assoc,←w.1,w.2,show rail n+2*i.val-3+3=rail n+2*i.val by omega] at z

theorem Corridor.fence (h : Corridor x n i) (l : t≤date n)
    (a : rail n-2≤j) (b : j<rail n) : frame x t j=stock (86+t) j := by
  by_cases u : t<date n+wait i
  · exact h.early u a (by omega)
  rw [show t=date n+wait i by omega,h.final a (by omega),if_neg (by omega)]

theorem frameView (x : Row) (a j : Int) (t : Nat) :
    frame (view x a) t j=frame x t (a+j) := by
  rw [frame,Fir.view_run,view,frame,Int.add_assoc]

private theorem contactBits : ∀i : Slot,∀r : Fin 8,r.val<size i →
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
  change i.val<4 at f
  rw [sample,frameView,←Ruler.add,h.final (by omega) (by unfold size at l;omega),
    stock,bit.same (j:=93+11*↑(wait i)+r) (by unfold rail date;omega)]
  simp only [show rail n-242+(242+↑r)=rail n+2*i.val ↔ r=2*i.val by omega]
  exact contactBits i ⟨r,by unfold size at l;omega⟩ l

end Rule30.HiddenTile.Ivy
