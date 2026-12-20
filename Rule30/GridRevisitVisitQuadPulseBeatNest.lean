import Rule30.GridRevisitVisitQuadPulseBeatTriadForever

/-!
An arbitrary finite prefix on the Q drive runs unchanged in parallel with an independently loaded growing counter. The prefix observations are exact at all times. The two periodic exterior words and their absolute phases are common.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Nest
open Ruler (frame)
open Three (East western)

def inner (i : Nat) := frame (runFrom false) (96*i)
theorem growing (j : Nat) : Grows (inner j) j := by
  simpa only [inner,Nat.zero_add] using primary.after j

namespace Splice

def load (x : Row) (m j : Nat) :=
  board (Rec.concat (western x) (m) (western (inner j)))
def offset (m j : Nat) := m+port j

variable {x y : Row} {i j m w : Nat}

theorem front (h : East x 4) (m j t : Nat) :
    ∀p : Int, -↑m<p → frame (load x m j) t p=frame x t p := by
  have e : ∀p:Int, p≥(1:Int)-↑m → load x m j p=x p := by
    intro p l
    by_cases z : 0<p
    · exact ((installed _).1 p z).trans (h p z).symm
    let r := (-p).toNat
    have d : r<m := by unfold r;omega
    rw [show p= -↑r by unfold r;omega]
    change western (load x m j) r=western x r
    rw [load,(installed _).2]
    exact if_pos d
  exact fun p l => Ruler.same e t p (by omega)

theorem back (x : Row) (m j : Nat) (p : Int) (l : p≤0) :
    load x m j (p-↑m)=inner j p := by
  let r := (-p).toNat
  rw [show p-↑m= -↑(m+r:Nat) by unfold r;omega,
    show p= -↑r by unfold r;omega]
  change western (load x m j) (m+r)=western (inner j) r
  rw [load,(installed _).2]
  exact congrFun (Rec.tail _ _ _) r

theorem cone (x : Row) (m j t : Nat) (p : Int) (l : p+2*↑t≤0) :
    frame (load x m j) t (p-↑m)=frame (inner j) t p := by
  induction t generalizing p with
  | zero => rw [Ruler.origin,Ruler.origin];exact back x m j p (by omega)
  | succ t ih =>
    rw [Three.drift,Three.drift,show p-↑m+1=p+1-↑m by omega,
      show p-↑m+2=p+2-↑m by omega,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem loaded (x : Row) (m j : Nat) :
    Active (load x m j) (offset m j) j false := by
  have q := growing j
  refine ⟨(installed _).1,?_,?_⟩
  · intro t l
    have e := l
    rw [List.length_append,List.length_reverse,stack,Field.train_size,
      show (Field.register false).length=11 by rfl] at e
    rw [←q.2.1 t l,trit,trit,offset,
      show (2:Int)-↑(m+port j:Nat)=2-↑(port j)-↑m by omega,
      show (1:Int)-↑(m+port j:Nat)=1-↑(port j)-↑m by omega,
      cone _ _ _ _ _ (by unfold port;omega),cone _ _ _ _ _ (by unfold port;omega)]
  rw [load,(installed _).2,offset,Rec.split,Rec.tail]
  exact q.2.2

theorem outer (x : Row) (m j k : Nat) :
    Active (frame (load x m j) (96*k)) (offset m (j+k)) (j+k) false := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,Ruler.origin];exact loaded _ _ _
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,←Nat.add_assoc,show offset m (j+k+1)=offset m (j+k)+152 by
      unfold offset port;omega]
    exact ih.advance (by unfold offset port;omega)

theorem exterior (x : Row) (m j : Nat) :
    East (load x m j) 4 ∧
    ∀r,western (load x m j) (offset m j+r)=Wake.stock r ∧
       western (load x m j) (offset m j+r+152)=Wake.stock r := by
  have a := loaded x m j
  refine ⟨a.1,fun r => ⟨congrFun a.2.2 r,?_⟩⟩
  rw [Nat.add_assoc]
  exact (congrFun a.2.2 (r+152)).trans (by simp [Wake.stock,Wake.stream])

theorem retained (h : East x 4) {r k : Nat} {b : Bool} (p : r≤m)
    {t : Nat} (f : Train (frame x t) r k b) (j : Nat) :
    Train (frame (load x m j) t) r k b := by
  intro s d
  rw [←f s d,trit,trit,←Ruler.add,←Ruler.add,
    front h m j _ _ (by omega),front h m j _ _ (by omega)]

end Splice

def load (x : Row) (m j : Nat) :=
  board (Rec.concat (western x) (152*m) (western (inner j)))
def offset (m j : Nat) := 152*m+port j

variable {x y : Row} {i j m w : Nat}

theorem front (h : East x 4) (m j t : Nat) :
    ∀p : Int, -↑(152*m:Nat)<p → frame (load x m j) t p=frame x t p :=
  Splice.front h (152*m) j t

theorem back (x : Row) (m j : Nat) (p : Int) (l : p≤0) :
    load x m j (p-↑(152*m:Nat))=inner j p :=
  Splice.back x (152*m) j p l

theorem cone (x : Row) (m j t : Nat) (p : Int) (l : p+2*↑t≤0) :
    frame (load x m j) t (p-↑(152*m:Nat))=frame (inner j) t p :=
  Splice.cone x (152*m) j t p l

theorem loaded (x : Row) (m j : Nat) :
    Active (load x m j) (offset m j) j false :=
  Splice.loaded x (152*m) j

theorem outer (x : Row) (m j k : Nat) :
    Active (frame (load x m j) (96*k)) (offset m (j+k)) (j+k) false :=
  Splice.outer x (152*m) j k

theorem exterior (x : Row) (m j : Nat) :
    East (load x m j) 4 ∧
    ∀r,western (load x m j) (offset m j+r)=Wake.stock r ∧
       western (load x m j) (offset m j+r+152)=Wake.stock r :=
  Splice.exterior x (152*m) j

theorem retained (h : East x 4) {r k : Nat} {b : Bool} (p : r≤152*m)
    {t : Nat} (f : Train (frame x t) r k b) (j : Nat) :
    Train (frame (load x m j) t) r k b :=
  Splice.retained (m:=152*m) h p f j

theorem both (i j m k : Nat) (l : i+k<m) :
    let y := frame (load (inner i) m j) (96*k)
    Status y (i+k) false ∧ Active y (offset m (j+k)) (j+k) false := by
  have q := growing i
  exact ⟨retained (m:=m) q.1 (r:=port (i+k)) (by unfold port;omega) (q.after k).2.1 j,
    outer _ _ _ _⟩

end Quad.Pulse.Beat.Toggle.Nest

end Rule30.Grid.Revisit.Visit
