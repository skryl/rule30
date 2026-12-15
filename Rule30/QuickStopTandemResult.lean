import Rule30.QuickStopTandemAlarm

/-! In the ordinary run both pairs arrive at contacts 24 and 43. A
separate one-cell change to either bit of either delivery keeps the
oscillator in phase forever. The corrupted queues are not claimed to
implement further source steps. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

def which (late : Bool) := if late then 4 else 2
def tap (last : Bool) : Int := if last then 43 else 24
def damaged (late last : Bool) :=
  Triplet.flip (run initial (22*which late)) (tap last)
def patch (late last : Bool) :=
  packed true true (which late) ^^^ (if last then 2^42 else 2^23)

def settle (late last : Bool) :=
  if late then (if last then 5 else 2) else (if last then 22 else 23)
def index (late last : Bool) : Fin (state false).size :=
  ⟨if late then (if last then 7 else 10) else (if last then 11 else 8),
    by cases late <;> cases last <;> decide⟩

theorem edited (late last : Bool) : damaged late last=seedRow (patch late last) := by
  have g := snapshot true true (j:=which late) (by cases late <;> decide)
  rw [command,ordinary] at g
  rw [damaged,g,patch]
  cases last
  · exact Triplet.one _ 23
  exact Triplet.one _ 42

theorem alteration (late last : Bool) :
    tape (damaged late last)=
      (tape (run initial (22*which late))).take 3 ++ [!last,!last] ∧
    head (damaged late last)=head (run initial (22*which late)) ∧
    gate (damaged late last)=gate (run initial (22*which late)) := by
  have g := snapshot true true (j:=which late) (by cases late <;> decide)
  rw [command,ordinary] at g
  rw [edited,g,tape,tape,head,head,gate,gate,wires_seed,wires_seed]
  cases late <;> cases last <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem check (late last : Bool) :
    patch late last%2^20=0xa5a8e ∧
    clear (patch late last) (settle late last)=true ∧
    raw (patch late last) (settle late last)%2^35=(state false).get (index late last) := by
  cases late <;> cases last <;> exact ⟨rfl,rfl,rfl⟩

theorem silent (late last : Bool) : Fresh.Silent (damaged late last) := by
  rw [edited]
  obtain ⟨p,e,z⟩ := check late last
  exact Fresh.silence (Port.init p) (east _ _) e z

def experiment (late last : Bool) (t : Nat) :=
  if t<22*which late then run initial t else run (damaged late last) (t-22*which late)

theorem only (late last : Bool) (j : Int) :
    experiment late last (22*which late) j≠run initial (22*which late) j ↔ j=tap last := by
  rw [experiment,if_neg (by omega),Nat.sub_self]
  exact Triplet.unique _ _ _

theorem cancel (late last : Bool) :
    (∀ t,experiment late last t 3=idle t) ∧
    ∀ t,¬alarm (experiment late last) t := by
  have q (t : Nat) : experiment late last t 3=idle t := by
    rw [experiment]
    split
    · exact normal.1 _ (by unfold which at *;split at * <;> omega)
    rw [(silent late last).1,idle,idle,show (t-22*which late)%11=t%11 by omega]
  exact ⟨q,fun _ => quiet (fun j _ => q j)⟩

theorem joint (a b : Bool) :
    (path a b 44 43=a ∧ path a b 88 29=a ∧ path a b 88 43=b) ∧
    (∀ j≤count a b,tape (command a b j)=queue a b j) ∧
    (∀ j≤count a b,tape (command a b j)=[] ↔ j=count a b) ∧
    (∀ t<due a b,path a b t 3=idle t) ∧
    (∀ t,alarm (path a b) t ↔ t=due a b) ∧
    due a b=142+44*a.toNat+44*b.toNat := by
  refine ⟨⟨(contact a b).1,(contact a b).2.2⟩,fun _ l => (measured l).1,
    fun _ l => (accept l).1,fun _ => clock a b,report a b,?_⟩
  cases a <;> cases b <;> decide

end Rule30.Quick.Stop.Free.Port.Tandem
