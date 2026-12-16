import Rule30.CompassQueueFlareDriftSwitchDelay

/-! While the changed symbol approaches the head, its exact physical value appears on a single moving line. Inverting that line at any age switches the whole decoded continuation, including the first empty or permanent heartbeat. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

variable {m d t n j q k : Nat}

def remaining (m d : Nat) := 2*m-d
def station (m d : Nat) := last m-d
def start (n d : Nat) := 2*n+d
def ahead (m d : Nat) := spin (remaining m d) []
def behind (m d : Nat) := true::pairs (m-(remaining m d+1)/2)
def frame (m d : Nat) (b : Bool) := aphase (remaining m d) (ahead m d ++ (b::behind m d))

theorem frame_eq (m d : Nat) (b : Bool) :
    frame m d b=turn m [b,true] (remaining m d) := by
  simp only [frame,ahead,behind,spin,turn,List.append_nil,List.cons_append]
  split <;> rfl

theorem distance (m d : Nat) : (ahead m d).length=2*m-d := by
  unfold ahead spin remaining
  split <;> simp only [List.length_append,List.length_nil,List.length_cons,pairs_length] <;> omega

theorem ordinary (h : d≤2*m) (n : Nat) : steady m (start n d)=frame m d false := by
  rw [frame_eq,turn,aphase,spin,steady]
  let r := remaining m d
  have l : r≤2*m := by unfold r remaining;omega
  have j (a b : Nat) : pairs a++pairs b=pairs (a+b) := by
    induction a with
    | zero => simp [pairs]
    | succ a ih =>
      rw [pairs,List.cons_append,List.cons_append,ih,show a+1+b=a+b+1 by omega];rfl
  have f : [false,true]++pairs (m-(r+1)/2)=pairs (m-(r+1)/2+1) := by rfl
  rw [show remaining m d=r from rfl,f]
  by_cases e : r%2=0
  · rw [if_pos (by unfold r remaining at e;unfold start;omega : (start n d)%2=0),
      if_pos e,if_pos e,j,show r/2+(m-(r+1)/2+1)=m+1 by omega]
  rw [if_neg (by unfold r remaining at e;unfold start;omega : (start n d)%2≠0),
    if_neg e,if_neg e,List.cons_append,j,show r/2+(m-(r+1)/2+1)=m by omega]

theorem altered (h : d≤2*m) (n : Nat) : sent m n (start n d)=frame m d true := by
  rw [start,following (by unfold last;omega),written (Nat.le_refl m) (by unfold span;omega),
    state_input (by unfold span;omega),show span m m-d-(5*m+6)=remaining m d by
      unfold span remaining;omega,frame_eq]

theorem landed (h : d≤2*m) (n : Nat) :
    run (row m n) (testAt (start n d)) (line (station m d))=false ∧
    run bare (testAt (start n d)) (line (station m d))=true := by
  have k : start n d≤launchIndex m n := by unfold start launchIndex last;omega
  have v := comparison k
  rw [show launchIndex m n-start n d=station m d by unfold launchIndex start station;omega] at v
  exact v

theorem physical (h : d≤2*m) (n : Nat) :
    let j := start n d
    let q := station m d
    let tape (x : Row) := readAt m x j
    let edit (x : Row) := !(run x (testAt j) (line q))
    (ahead m d).length=2*m-d ∧
      tape bare=frame m d (edit bare) ∧ tape (row m n)=frame m d (edit (row m n)) ∧
      edit bare=false ∧ edit (row m n)=true := by
  dsimp only
  rw [(landed h n).1,(landed h n).2,negative,ordinary h]
  exact ⟨distance ..,rfl,altered h n,rfl,rfl⟩

theorem remove (h : d≤2*m) (n : Nat) :
    let j := start n d
    let q := station m d
    let x := row m n
    Quiet (ring x j q) ∧ ∀t,j≤t → sample m x j q t=readAt m bare t := by
  dsimp only
  have k : start n d≤launchIndex m n := by unfold start launchIndex last;omega
  rw [row,show station m d=launchIndex m n-start n d by unfold station launchIndex start;omega]
  exact ⟨silent k,fun _ l => resume k l m⟩

theorem insert (h : d≤2*m) (n : Nat) :
    let j := start n d
    let q := station m d
    let k := launchIndex m n
    First (double (ring bare j q)) (tickAt m k) ∧
    First (fun t => CTS.halted (sample m bare j q t)) k ∧
    ∀t,j≤t → t≤k → sample m bare j q t=sent m n t := by
  dsimp only
  have p : station m d≤last m := Nat.sub_le _ _
  have e : (station m d)%2=(m+start n d)%2 := by unfold station last start;omega
  have f : start n d+station m d=launchIndex m n := by unfold station last start launchIndex;unfold last;omega
  have a := interrupted p e
  rw [f] at a
  refine ⟨a.2,a.1,fun t l u => ?_⟩
  have g := picture (fullTime m n) u
  rw [active p e l (by omega),f,sent,readAt,row,arriving g (by unfold launchIndex start at *;omega)]

theorem advance (h : d<2*m) (n : Nat) :
    testAt (start n (d+1))=testAt (start n d)+572 ∧
    line (station m (d+1))=line (station m d)-286 ∧
    run (row m n) (testAt (start n d)) (line (station m d))=
      run (row m n) (testAt (start n (d+1))) (line (station m (d+1))) := by
  rw [(landed (by omega : d≤2*m) n).1,(landed (by omega : d+1≤2*m) n).1]
  unfold start testAt station line last
  exact ⟨by omega,by omega,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
