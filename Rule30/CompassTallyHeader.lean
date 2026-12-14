import Rule30.CompassTallyRead

/-!
An independent word of any length is carried by the returning
header. It never has to be reinstalled. The parity is translated
to ray zero so that its location and that of the decision bit do
not depend on the header contents or the count.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open HeadContact (Train)
open HeadSplit (bare header)
open Pulse (Word)
open Ruler (frame add)

def Board.mount (q : Board) (a b : Nat) := PhaseReader.atSite (q.row a b) q.r

theorem Board.moved (q : Board) (a b t : Nat) :
    frame (q.mount a b) t = PhaseReader.atSite (frame (q.row a b) t) q.r := by
  funext j
  rw [frame,Board.mount,PhaseReader.shift,PhaseReader.atSite,frame,Int.add_assoc]

theorem Board.running (q : Board) {a : Nat} (h : a≤q.cap) (b n : Nat) :
    let t := q.elapsed a b n
    let s := iterateSource q.next (a,b) n
    let x := frame (q.mount a b) t
    x=q.mount s.1 s.2 ∧
      run (q.mount a b) t (2+↑t)=flag s.1 ∧ run (q.mount a b) t (↑t)=parity s.2 ∧
      run (q.mount a b) (t+1) (↑(t+1:Nat))=
        (run (q.mount a b) t (↑t) ^^ run (q.mount a b) t (2+↑t)) := by
  obtain ⟨_,u,f⟩ := q.simulation h b n
  have eq : frame (q.mount a b) (q.elapsed a b n) =
      q.mount (iterateSource q.next (a,b) n).1 (iterateSource q.next (a,b) n).2 := by
    rw [q.moved,f];rfl
  let t := q.elapsed a b n
  let s := iterateSource q.next (a,b) n
  have gate : frame (q.mount a b) t 2=flag s.1 := by
    rw [eq,Board.mount,PhaseReader.atSite,(q.wires u _).1]
  have p : frame (q.mount a b) t 0=parity s.2 := by
    rw [eq,Board.mount,PhaseReader.atSite,Int.add_zero,q.literal u]
  have w : frame (q.mount a b) (t+1) 0=parity (nextB s.1 s.2) := by
    rw [add,eq,q.moved,PhaseReader.atSite,Int.add_zero,q.written u]
  rw [frame,Int.zero_add] at p w
  refine ⟨eq,gate,p,?_⟩
  rw [w,p,show run (q.mount a b) t (2+↑t)=flag s.1 from gate,(bump ..).2]

/-- A geometric width n suffices for all starts 0≤A≤n,
independently of the retained word and B. -/
def board (n : Nat) (data : Word) : Board where
  e := bare data.length (Watched.pack data)
  i := 2*n+4
  room := by have h := ((bare data.length (Watched.pack data)).bounds (2*n+4)).1;omega

def dist (n : Nat) (data : Word) := (board n data).e.distance (board n data).i
def period (k : Nat) := HeadBoundary.power (k+2)
def upper (n k : Nat) := 2*(period k*2^(2*n+4))+k+1

theorem room (n : Nat) (data : Word) : n≤(board n data).cap := by
  have h := ((board n data).e.bounds (2*n+4)).1
  change n≤((board n data).e.distance (2*n+4)-3)/2
  omega

theorem distance (n : Nat) (data : Word) :
    (board n data).r= -(dist n data:Int) ∧ dist n data+data.length+1≤upper n data.length := by
  have h := ((board n data).e.bounds (board n data).i).2
  change dist n data<2*(period data.length*2^(2*n+4)) at h
  refine ⟨?_,by unfold upper;omega⟩
  change (0:Int)-dist n data=_
  omega

def tick (q : Board) (a b : Nat) := q.P*rank b+q.age a

theorem seed (q : Board) (a b : Nat) : q.row a b=frame q.e.seed (tick q a b) := by
  rw [Board.row,Board.epoch,Train.phase,←add,tick,Board.P,Train.spacing,Nat.mul_assoc]

theorem edge (n a b : Nat) (data : Word) :
    let q := board n data
    let x := q.mount a b
    let l := (dist n data:Int)-2*↑(tick q a b)
    let u := (dist n data:Int)+data.length+1
    x l=true ∧ x u=true ∧ (∀ j, j<l ∨ u<j → x j=false) := by
  let q := board n data
  have s : q.e.site=0 := rfl
  have r : q.r= -(dist n data:Int) := (distance n data).1
  have e : q.e.seed=header data.length (Watched.pack data) := rfl
  have h : ∀ i>(data.length:Int)+1, q.e.seed i=false := by rw [e];exact HeadSplit.above _ _
  have a1 := Pulse.dark h (tick q a b)
  have v : q.e.seed (↑data.length+1)=true := by rw [e];simp [header]
  dsimp only [Board.mount,PhaseReader.atSite]
  rw [seed]
  change frame q.e.seed _ (q.r+_)=true ∧ frame q.e.seed _ (q.r+_)=true ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [frame,show q.r+(↑(dist n data)-2*↑(tick q a b))+↑(tick q a b)=q.e.site-↑(tick q a b)
      by omega]
    exact (q.e.start.after _).1
  · rw [show q.r+(↑(dist n data)+↑data.length+1)=↑data.length+1 by omega,a1.1,v]
  intro j u
  change frame q.e.seed (tick q a b) (q.r+j)=false
  rcases u with l|l
  · rw [frame]
    exact (q.e.start.after _).2 _ (by change j<↑(dist n data)-2*↑(tick q a b) at l;omega)
  exact a1.2 _ (by omega)

def roll (k s : Nat) := period k*(s+1)-s
def stored (k s : Nat) (x : Row) : Word :=
  List.ofFn fun i : Fin k => frame x (roll k s) (↑i.val+1)

theorem retained (n a b : Nat) (data : Word) :
    let q := board n data
    stored data.length (q.age a) (q.row a b)=data := by
  let q := board n data
  have p : q.e.period=period data.length := rfl
  have enough : q.age a≤period data.length*(q.age a+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (p ▸ q.e.active))
  have h : frame (q.row a b) (roll data.length (q.age a))=
      q.e.phase (2^q.i*rank b+(q.age a+1)) := by
    rw [Board.row,←add,roll,Nat.add_sub_of_le enough,Train.phase_add,p]
    rfl
  change stored data.length (q.age a) (q.row a b)=data
  apply List.ext_getElem
  · simp [stored]
  intro i hi hj
  simp only [stored,List.getElem_ofFn,h]
  rw [q.e.reset _ _ (by change (0:Int)≤↑i+1;omega)]
  change header data.length (Watched.pack data) (↑i+1)=_
  rw [header,if_neg (by omega),if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Tally
