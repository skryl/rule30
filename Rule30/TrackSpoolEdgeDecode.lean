import Rule30.TrackSpoolEdgeTokens

/-! Two layouts have the same intermediate agenda. A bit is a
32-letter slot. Its last sixteen letters are zeros or aligned
pairs. The fifth thinning samples exactly the second of those
sixteen letters, returning the programmed phase at the same time. -/
namespace Rule30.TrackSpool.Edge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1200000

def tail (p : Bool) := if p then 1 else 17
def tile (b : Bool) := Choice.zeros 16 ++ if b then letters 8 else Choice.zeros 16
def agenda (p : Bool) (v : Word) :=
  Choice.zeros 15 ++ (v.flatMap tile ++ Choice.zeros (tail p))
def penultimate (p : Bool) (v : Word) := 2*v.length+(if p then 1 else 2)

theorem width (b : Bool) : (tile b).length=32 := by cases b <;> rfl

theorem size (p : Bool) (v : Word) :
    (agenda p v).length=2^4*penultimate p v := by
  have g : (v.flatMap tile).length=32*v.length := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      rw [List.flatMap_cons,List.length_append,width,ih,List.length_cons,Nat.mul_succ];omega
  cases p <;> simp [agenda,penultimate,tail,Choice.zeros,g] <;> omega

theorem data (v z : Word) (i : Nat) (l : i<v.length) :
    (v.flatMap tile ++ z)[32*i+17]?=v[i]? := by
  induction v generalizing i with
  | nil => contradiction
  | cons b v ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [width];decide)]
      cases b <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [width];omega),width,
        show 32*(i+1)+17-32=32*i+17 by omega,List.getElem?_cons_succ]
      exact ih _ (by simpa using l)

theorem select (p : Bool) (v : Word) (i : Nat) (l : i<(false::v).length) :
    (agenda p v)[2^4*(2*i)]?=(false::v)[i]? := by
  cases i with
  | zero => rfl
  | succ i =>
    have e : (Choice.zeros 15).length=15 := rfl
    rw [agenda,List.getElem?_append_right (by omega),e,
      show 2^4*(2*(i+1))-15=32*i+17 by omega,List.getElem?_cons_succ]
    exact data _ _ _ (by simpa using l)

theorem decode (p : Bool) (v : Word) : machine.state (false,agenda p v) 5=(p,false::v) := by
  obtain ⟨u,h,e,g⟩ := Track.down payload _ _ _ (size p v)
  have q : decide (u.length%2=1)=p := by
    rw [e];cases p <;> simp [penultimate] <;> omega
  have r : Track.thin u=false::v := by
    apply List.ext_getElem
    · rw [Track.thin_length,e,List.length_cons]
      unfold penultimate;split <;> omega
    intro i l k
    have b := (Track.thin_at u i).trans ((g _).trans (select p v i k))
    rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem k] at b
    exact Option.some.inj b
  rw [machine,Weave.Machine.state,h,Track.halve,q,r]

def sequenceCode (b : Bool) : Word := Choice.zeros 16 ++ if b then [true] else Choice.zeros 16
def instructions (p : Bool) (v : Word) :=
  Choice.zeros 15 ++ (v.flatMap sequenceCode ++ Choice.zeros (tail p))

theorem zeros (n : Nat) : stream (Choice.zeros n)=Choice.zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show Choice.zeros (n+1)=false::Choice.zeros n from rfl,stream,List.flatMap_cons,
      ←stream,ih];rfl

theorem slots (p : Bool) (v : Word) : stream (instructions p v)=agenda p v := by
  have g : stream (v.flatMap sequenceCode)=v.flatMap tile := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      rw [List.flatMap_cons,stream,List.flatMap_append,←stream,←stream,ih,List.flatMap_cons]
      cases b <;> rfl
  rw [instructions,stream,List.flatMap_append,List.flatMap_append,←stream,←stream,←stream,zeros,g,zeros];rfl

theorem number (p : Bool) (v : Word) : (instructions p v).count true=v.count true := by
  have g : (v.flatMap sequenceCode).count true=v.count true := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      cases b <;> simp [sequenceCode,Choice.zeros,List.count_append,List.count_replicate,ih] <;>
        omega
  simp [instructions,Choice.zeros,List.count_append,List.count_replicate,g]

theorem recover {d : Nat} (a : 0<d) (p : Bool) (v : Word) (h : 2*v.count true≤quarter d) :
    machine.state (true,Depth.word d 0 (encode d (instructions p v))) (3*d+8)=(p,false::v) := by
  rw [show 3*d+8=3*d+3+5 by omega,Weave.Machine.advance,compiled a
    (by rw [number];exact h),slots,decode]

end Rule30.TrackSpool.Edge
