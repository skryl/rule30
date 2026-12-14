import Rule30.CompassTallyHeader

/-!
The reader needs the layout width and retained word length. It
gets neither the contents of the word nor the initial counts.
The observed rightmost one determines the header placement.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open Pulse (Word)
open Ruler (frame)

def locate (n k : Nat) (x : Row) :=
  let u := upper n k
  u-Odometer.first (fun j => x (↑u-↑j)) u-k-1

def unmount (d : Nat) (x : Row) := PhaseReader.atSite x d

def elapsedAt (d : Nat) (x : Row) :=
  let cap := (d-3)/2
  cap+1-Odometer.first (fun i => x (↑i+1)) (2*cap+1)/2

def recover (n k : Nat) (x : Row) :=
  let d := locate n k x
  stored k (elapsedAt d x) (unmount d x)

def read (n k w : Nat) (x : Row) :=
  let data := recover n k x
  let q := board n data
  let y := unmount (locate n k x) x
  let a := q.readA y
  (a,q.readB a y w,data)

theorem located (n a b : Nat) (data : Word) :
    locate n data.length ((board n data).mount a b)=dist n data := by
  obtain ⟨_,t,none⟩ := edge n a b data
  have h := (distance n data).2
  let u := upper n data.length
  let j := u-(dist n data+data.length+1)
  have z : (↑u-↑j:Int)=↑(dist n data)+↑data.length+1 := by unfold j u;omega
  have d : j≤u := by unfold j;omega
  have f : Odometer.first (fun i => (board n data).mount a b (↑u-↑i)) u=j := by
    apply found d
    · rw [z];exact t
    intro i hi
    exact none _ (.inr (by omega))
  rw [locate]
  rw [f]
  unfold j u
  omega

theorem unmounted (n a b : Nat) (data : Word) :
    let q := board n data
    unmount (dist n data) (q.mount a b)=q.row a b := by
  funext i
  dsimp only [unmount,PhaseReader.atSite,Board.mount]
  rw [(distance n data).1,show -↑(dist n data)+(↑(dist n data)+i)=i by omega]

theorem aged (n b : Nat) (data : Word) {a : Nat} (h : a≤(board n data).cap) :
    let q := board n data
    elapsedAt (dist n data) (q.mount a b)=q.age a := by
  let q := board n data
  have t := q.measured h b
  rw [Board.readA] at t
  have r : (fun i : Nat => q.mount a b (↑i+1))=(fun i : Nat => q.row a b (q.r+↑i+1)) := by
    funext i;rw [Board.mount,PhaseReader.atSite,Int.add_assoc]
  change q.cap+1-Odometer.first (fun i => q.mount a b (↑i+1)) (2*q.cap+1)/2=q.age a
  rw [r,t]
  rfl

theorem recovered (n b : Nat) (data : Word) {a : Nat} (h : a≤(board n data).cap) :
    recover n data.length ((board n data).mount a b)=data := by
  rw [recover]
  rw [located,unmounted,aged n b data h]
  exact retained n a b data

theorem decoded (n b w : Nat) (data : Word) {a : Nat} (h : a≤(board n data).cap) :
    read n data.length w ((board n data).mount a b)=(a,b%2^w,data) := by
  rw [read]
  rw [recovered n b data h,located,unmounted]
  obtain ⟨p,f⟩ := (board n data).decoded h b w
  rw [f,p]

def crop (r : Nat) (x : Row) : Row :=
  fun i => if -(r:Int)≤i ∧ i≤r then x i else false

def decode (n k radius : Nat) (x : Row) := read n k (radius.log2+1) (crop radius x)

def radius (n a b : Nat) (data : Word) :=
  upper n data.length+2*tick (board n data) a b

theorem contained (n a b : Nat) (data : Word) {u : Nat} (p : radius n a b data≤u) :
    crop u ((board n data).mount a b)=(board n data).mount a b := by
  funext i
  rw [crop]
  split
  · rfl
  have d := (distance n data).2
  unfold radius at p
  exact ((edge n a b data).2.2 i (by omega)).symm

theorem exact_read (n b : Nat) (data : Word) {a : Nat} (h : a≤(board n data).cap)
    {u : Nat} (p : radius n a b data≤u) :
    decode n data.length u ((board n data).mount a b)=(a,b,data) := by
  let q := board n data
  have l : b+1≤rank b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have v : rank b≤q.P*rank b := Nat.le_mul_of_pos_left _ (q.e.positive q.i)
  have g : b≤u := by
    change upper n data.length+2*(q.P*rank b+q.age a)≤u at p
    omega
  have z : b<2^(u.log2+1) := Nat.lt_of_le_of_lt g Nat.lt_log2_self
  rw [decode,contained _ _ _ _ p,decoded n _ _ _ h,Nat.mod_eq_of_lt z]

theorem plus (q : Board) {a : Nat} (h : a≤q.cap) (b : Nat) :
    tick q (q.nextA a) (nextB a b)=tick q a b+q.cost a b := by
  rw [tick,tick,Board.nextA,nextB,Board.cost]
  by_cases z : a=0
  · rw [z,if_pos rfl,if_pos rfl,if_pos rfl,jump,Nat.mul_add]
    have e := q.positive 0 b
    rw [Board.cost,if_pos rfl,Board.span] at e
    unfold Board.span Board.age Board.L
    omega
  rw [if_neg z,if_neg z,if_neg z]
  unfold Board.age Board.L
  omega

theorem clock (q : Board) {a : Nat} (h : a≤q.cap) (b n : Nat) :
    let s := iterateSource q.next (a,b) n
    tick q s.1 s.2=tick q a b+q.elapsed a b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,Board.elapsed,←Nat.add_assoc,←plus q h]
    exact ih (q.bound h) _

theorem simulation (n b j : Nat) (data : Word) {a : Nat} (h : a≤(board n data).cap) :
    let q := board n data
    let t := q.elapsed a b j
    let s := iterateSource q.next (a,b) j
    let x := frame (q.mount a b) t
    decode n data.length (radius n a b data+2*t) x=(s.1,s.2,data) := by
  let q := board n data
  obtain ⟨_,u,_⟩ := q.simulation h b j
  have r := (q.running h b j).1
  dsimp only
  rw [r]
  apply exact_read n _ _ u
  unfold radius
  rw [clock q h b j]
  unfold q
  omega

end Rule30.Rotor.Front.Pair.Compass.Tally
