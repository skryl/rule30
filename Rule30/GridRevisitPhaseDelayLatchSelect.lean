import Rule30.GridRevisitPhaseDelayLatchTape

/-!
Use one literal bit to select one of two addresses a full 3060
ticks apart. At the first requested record, stored one activates
the earlier coincidence slot. Zero lets the second activate.
Both unused branches and unrequested records are dormant until
a pulse arrives. The western continuation is completely free.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Select
open HiddenFollow HiddenFollow.Phase
open Pair (Bits replace)
open Pair.Converter (install)
open Bridge (Arrival)
open HiddenTile.Relay (put)
open Ruler (frame)

def requests (q : Bits) : Bits := fun i => if i%9=0 then q (i/18) else false
def payload (w : Bits) : Bits := fun i =>
  if i%18=0 then w (i/18) else decide (i%18=9)
def index (w : Bits) (k : Nat) := 9*(2*k+(!w k).toNat)
def launch (j : Int) (x : Row) (q w : Bits) : Row := fun i =>
  if i<j then x i else frame (install j x (payload w) (requests q)) 2 i
def probe (j : Int) (k : Nat) := j+945+7020*↑k

variable {q : Bits} {k : Nat}

theorem initial (w : Bits) (h : First q k) :
    Pair.Initial (payload w) (requests q) (index w k) := by
  constructor
  · unfold payload requests index
    cases e : w k <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false]
    · rw [if_neg (by omega),decide_eq_true (by omega),if_pos (by omega),
        show 9*(2*k+1)/18=k by omega,h.1];rfl
    rw [if_pos (by omega),if_pos (by omega),show 9*(2*k+0)/18=k by omega,e,h.1];rfl
  intro i l
  rw [requests]
  split
  · rename_i z
    by_cases f : i/18<k
    · rw [h.2 _ f,Bool.and_false]
    unfold index at l
    cases e : w k with
    | true => rw [e] at l;simp at l;omega
    | false =>
      rw [e] at l
      simp only [Bool.not_false,Bool.toNat_true] at l
      rw [payload,if_pos (by omega),show i/18=k by omega,e,Bool.false_and]
  rw [Bool.and_false]

theorem west (j : Int) (x : Row) (q w : Bits) (i : Int) (l : i<j) :
    launch j x q w i=x i := if_pos l

theorem front (j : Int) (x : Row) (q w : Bits) (t : Nat) (i : Int) (l : j≤i) :
    frame (launch j x q w) t i=frame (install j x (payload w) (requests q)) (2+t) i := by
  rw [Ruler.add]
  exact Ruler.same (fun r u => if_neg (by omega)) t i l

theorem active (j : Int) (x : Row) (w : Bits) (a : First q k) :
    Arrival (launch j x q w) j 24 .low (742+3060*(2*k+(!w k).toNat)) := by
  have y := Pair.Converter.active j x _ _ (initial w a)
  refine ⟨?_,?_,by change _=18%34;omega⟩
  · intro r l
    obtain ⟨b,g,v⟩ := y.1 (2+r) (by unfold index;omega)
    refine ⟨b,?_,?_⟩
    · intro i l
      rw [front _ _ _ _ _ _ (by omega)]
      exact g i l
    rw [show 24+r=22+(2+r) by omega]
    exact v
  intro i l
  rw [front _ _ _ _ _ _ (by omega),
    show 2+(742+3060*(2*k+(!w k).toNat))=744+340*index w k by unfold index;omega]
  exact y.2.1 i l

theorem absent (j : Int) (x : Row) (w : Bits) (a : ∀i,q i=false) (t : Nat) :
    Border (frame (launch j x q w) t) j (24+t) := by
  obtain ⟨b,g,v⟩ := Pair.Converter.absent j x (payload w) (requests q)
    (by intro i;simp [requests,a]) (2+t)
  refine ⟨b,?_,?_⟩
  · intro i l
    rw [front _ _ _ _ _ _ (by omega)]
    exact g i l
  rw [show 24+t=22+(2+t) by omega]
  exact v

theorem cells (j : Int) (x : Row) (q w : Bits) (n : Nat) :
    launch j x q w (j+764+↑n)=
      Pair.board (payload w) (requests q) (fun _ => false) (16+↑n+↑(2:Nat)) := by
  rw [launch,if_neg (by omega),Pair.Converter.front]
  rfl

theorem raw (j : Int) (x : Row) (q w : Bits) (k : Nat) :
    launch j x q w (probe j k)=w k := by
  rw [show probe j k=j+764+↑(181+7020*k:Nat) by unfold probe;omega,cells,
    show (16:Int)+↑(181+7020*k:Nat)+↑(2:Nat)=Pair.probe (18*k) by rw [Pair.location];omega,
    Pair.raw,payload,if_pos (by omega),show 18*k/18=k by omega]

theorem changed (w : Bits) (k : Nat) (d : Bool) :
    payload (replace w k d)=replace (payload w) (18*k) d := by
  funext i
  unfold payload replace
  by_cases e : i=18*k
  · rw [if_pos e,if_pos (by omega),if_pos (by omega)]
  rw [if_neg e]
  dsimp only
  split
  · rw [if_neg (by omega)]
  rfl

theorem edit (j : Int) (x : Row) (q w : Bits) (k : Nat) (d : Bool) :
    put (launch j x q w) (probe j k) d=launch j x q (replace w k d) := by
  funext i
  by_cases l : i<j+764
  · rw [put,if_neg (by unfold probe;omega),launch,launch,changed]
    split
    · rfl
    rw [frame,frame]
    symm
    apply Rule30.light_cone
    intro r a b
    rw [install,install]
    split
    · rfl
    split
    · rfl
    exact Pair.remote _ _ _ _ _ _ (by unfold Pair.home;omega) (by unfold Pair.home;omega)
  let n := (i-(j+764)).toNat
  rw [put,show i=j+764+↑n by unfold n;omega,cells,cells,changed,←Pair.edit,put]
  simp only [
    show (j+764+↑n=probe j k)=(16+↑n+↑(2:Nat)=Pair.probe (18*k)) by
      rw [Pair.location];apply propext;unfold probe;omega]

def base : Bits := fun _ => false
def stock (r : Int) := Pair.board (payload base) base base (18+r)

theorem periodic (r : Int) (l : 0≤r) : stock (r+7020)=stock r := by
  let y := Pair.load (payload base) base base
  have u : ∀i,i≥16 → HiddenTile.Fir.view y 7020 i=y i := by
    intro i b
    rw [HiddenTile.Fir.view]
    unfold y
    rw [Pair.load,Pair.load,if_neg (by omega),if_neg (by omega)]
    dsimp only [payload,base]
    rw [show (7020+i-16).toNat/390%18=(i-16).toNat/390%18 by omega,
      show (7020+i-16)%390=(i-16)%390 by omega]
  have e := Ruler.same u 2 (16+r) (by omega)
  rw [Tap.plane,HiddenTile.Fir.view,frame,frame,show 7020+(16+r)+↑(2:Nat)=18+(r+7020) by omega,
    show 16+r+↑(2:Nat)=18+r by omega] at e
  exact e

theorem east (j : Int) (x : Row) (q w : Bits) (N : Nat)
    (a : ∀k,N≤k → q k=false ∧ w k=false) (i : Int) (l : j+764+7020*↑N≤i) :
    launch j x q w i=stock (i-(j+764)) := by
  let n := (i-(j+764)).toNat
  have b : ∀r : Int,r≥(16:Int)+7020*↑N →
      Pair.load (payload w) (requests q) base r=Pair.load (payload base) base base r := by
    intro r h
    obtain ⟨u,v⟩ := a ((r-16).toNat/390/18) (by omega)
    rw [Pair.load,Pair.load,if_neg (by omega),if_neg (by omega)]
    simp only [payload,requests,base,u,v,ite_self]
  have e := Ruler.same b 2 (16+↑n) (by unfold n;omega)
  rw [frame,frame] at e
  rw [show i=j+764+↑n by unfold n;omega,cells,stock,show j+764+↑n-(j+764)=↑n by omega,
    show (18:Int)+↑n=16+↑n+↑(2:Nat) by omega]
  exact e

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Select
