import Rule30.TwoFiveLatch

/-!
At each handoff, the old sticky success bit, the active prefix bit
and the next literal are present together. Changing the literal
only affects this occurrence. The original receiver remains correct
on the edited future, even at arbitrarily late times.
-/
namespace Rule30.Two.Feedback.Five.Latch
open Control Recurrent Recurrent.Line Packet Wall Routing.Op

def tape : List Test → Device
  | [] => Device.skip
  | a::u => a.gate.seq (tape u)

theorem cost (u : List Test) : (tape u).cost=2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [tape,Device.cost_seq,ih,List.length_cons,show a.gate.cost=2 by rfl];omega

theorem effect (u : List Test) (s : State) :
    (tape u).action s=u.foldl (fun i a => a.action i) s := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => rw [tape,Device.apply_seq,ih];rfl

theorem compose (u v : List Test) (s : State) :
    (tape (u++v)).action s=(tape v).action ((tape u).action s) := by
  simp only [effect,List.foldl_append]

variable {a : Test} {x y : Row} {s : State} {u v : List Test}

theorem step (h : (tape (a::u)).Live x y s) :
    (tape u).Live (frame x 2) y (a.action s) := h.split.2

theorem reverse (h : (tape (a::u)).Live x y s) :
    x (-1)=a.bit ∧ (tape (a.change::u)).Live (toggle x (-1)) y s := by
  obtain ⟨b,e⟩ := wire (a:=a) h.split.1.base
  refine ⟨b,?_,?_⟩
  · change LeftEq _ (Dense.load (a.change.codes++(tape u).tape) y)
    rw [Device.tape_append]
    exact e
  intro i l
  rw [toggle,if_neg (by omega)]
  exact h.data i l

theorem execute (h : (tape (u++v)).Live x y s) :
    (tape v).Live (frame x (2*u.length)) y ((tape u).action s) := by
  induction u generalizing x s with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact h
  | cons a u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,tape,Device.apply_seq]
    exact ih (step h)

def startAt (u : List Test) : Int := 6*↑((tape u).turns+(tape u).delay)
def site (u : List Test) (k : Nat) := startAt u-12*k-1
def row (u : List Test) (s : State) := (tape u).board s

theorem visible (u v : List Test) (s : State) :
    let z := run (row (u++v) s) (26*u.length)
    let j := site (u++v) u.length+1
    Has z j 8 (packet ((tape u).action s)) := by
  have h := execute (u:=u) (v:=v) (Device.start (tape (u++v)) (tape (u++v)).delay s)
  dsimp only
  intro i l
  have e := h.data i l
  rw [frame] at e
  dsimp only [row,Device.board,Device.placed,place]
  unfold place site startAt
  rw [translate,e]
  congr 1 <;> omega

theorem probe (u : List Test) (a : Test) (v : List Test) (s : State) :
    let w := u++a::v
    let z := run (row w s) (26*u.length)
    let j := site w u.length
    z j=a.bit ∧ ∀ t, detector.fires (run (toggle z j) t) ↔
      26*u.length+t=(tape w).date ∧ (tape (u++a.change::v)).action s=0 := by
  let w := u++a::v
  let d := tape w
  let k := d.delay
  let r := d.seed k s
  let z := run (row w s) (26*u.length)
  let j := site w u.length
  let f := tape (a.change::v)
  let y := frame r (2*u.length)
  have h : (tape (a::v)).Live y (Seal.tape (Line.clock k stripe)) ((tape u).action s) :=
    execute (u:=u) (v:=a::v) (Device.start d k s)
  obtain ⟨b,g⟩ := reverse h
  have n : d.turns=2*u.length+f.turns := by
    simp only [Device.turns,d,f,w,cost,List.length_append,List.length_cons]
    omega
  have c : f.Clear k := Device.generous (d:=f) (e:=d) (by unfold Device.turns at n;omega)
  have p (i : Int) : z i=y (i-6*↑(f.turns+k)) := by
    change run (place r (d.turns+k)) _ _=frame r _ _
    unfold place frame
    rw [translate]
    congr 1 <;> omega
  have vj : j=6*↑(f.turns+k)-1 := by
    change (6*↑(d.turns+k)-12*↑u.length-1:Int)=6*↑(f.turns+k)-1
    omega
  change z j=a.bit ∧ ∀ t, detector.fires (run (toggle z j) t) ↔ _
  refine ⟨by rw [p,vj,show 6*↑(f.turns+k)-1-6*↑(f.turns+k)=(-1:Int) by omega,b],?_⟩
  have e : toggle z j=place (toggle y (-1)) (f.turns+k) := by
    funext i
    unfold toggle place
    rw [p,vj]
    dsimp only
    split <;> split <;> first | rfl | omega
  intro t
  rw [e,Device.Live.pulse g c t,compose]
  apply and_congr _ Iff.rfl
  change t=13*(f.turns+k)+4 ↔ 26*u.length+t=13*(d.turns+k)+4
  omega

end Rule30.Two.Feedback.Five.Latch
