import Rule30.ForwardLoomContact
import Rule30.CompassQueueFlareRelayResult

/-!
Mount the same length-dependent western strip on both Relay branches.
The ordinary first mark survives. In a separate diagnostic, changing
the single generated head now suppresses every report forever.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape after)

def delay (t : Nat) := 223+209*t
def remaining (t : Nat) := 211+208*t
def headSite (t : Nat) : Int := 48+104*↑t

def initial (m : Nat) (b : Bool) := join (Relay.code.row (tape m b)) (delay (depth m))

theorem original (m : Nat) (b : Bool) (t : Nat) (ht : t<depth m+12+27) :
    ¬lit (run (Relay.code.row (tape m b)) t) := by
  cases b with
  | false => exact fun g => Relay.suppressed m ⟨t,(Prefix.fires _).mpr g⟩
  | true => exact (Relay.firstHit m).2 _ (by omega)

theorem start (m : Nat) (b : Bool) :
    Armed (Relay.code.row (tape m b)) (site 11) := by
  let x := Relay.code.row (tape m b)
  have y : Base (run x (depth m)) (site (8*depth m)) 47 := by
    rw [show x=Relay.code.row (tape m b) from rfl,Relay.arrivalRow]
    exact (Relay.ready ..).1
  have a (i : Int) (hi : i<site 11+4) : x i=bit (47+(i-site 11)) := by
    rw [Back.past y i (by dsimp [site,depth] at *;omega)]
    apply same
    dsimp [site]
    omega
  change Armed x _
  constructor
  · exact fun i hi => a i (by omega)
  simp only [Center.Reverse.word]
  repeat rw [a _ (by omega)]
  decide

theorem prior (m : Nat) (b : Bool) (t : Nat) (ht : t≤depth m+12) :
    Clear (run (Relay.code.row (tape m b)) t) (delay (depth m)-t) := by
  intro i hi
  rw [rail (start m b) (by omega) _ (fun j hj => original _ _ _ (by omega)) _ hi,plain]
  apply same
  dsimp [delay]
  omega

theorem installed (m : Nat) (b : Bool) :
    run (initial m b) (depth m+12)=
    join (run (Relay.board (8*depth m) (after m b)) 12) (remaining (depth m)) := by
  rw [initial,countdown (by dsimp [delay];omega) (fun i hi => prior m b i (by omega)),
    run_add,Relay.arrivalRow,show delay (depth m)-(depth m+12)=remaining (depth m) by
      dsimp [delay,remaining];omega]

theorem untouched (m : Nat) (b : Bool) (u : Nat) (i : Int)
    (a : ray (delay (depth m))+↑u<i) :
    run (initial m b) u i=run (Relay.code.row (tape m b)) u i :=
  above _ _ _ _ a

theorem before (m : Nat) (b : Bool) (i : Nat) (a : i<depth m+12) :
    ¬lit (run (initial m b) i) := by
  rw [initial,countdown (by dsimp [delay];omega) (fun s hs => prior _ _ _ (by omega))]
  exact (prior _ _ _ (by omega)).dark

theorem hit (m : Nat) : first (initial m true) (205+209*depth m) :=
  pass (Relay.firstHit m) (by dsimp [delay];omega)

theorem closedLoop (m : Nat) : ¬rings (initial m false) := by
  rintro ⟨i,e⟩
  by_cases a : i<depth m+12
  · exact before m false i a e
  rw [show i=depth m+12+(i-(depth m+12)) by omega,run_add,installed] at e
  have z : ¬rings (join (run (Relay.board (8*depth m) (after m false)) 12)
      (remaining (depth m))) := by
    apply late (Relay.ready ..) (by dsimp [depth];omega)
    · dsimp [aligned,remaining]
      omega
    intro s _
    exact fun g => Relay.sheltered _ _ ⟨s,g⟩
  exact z ⟨_,e⟩

theorem edge (m : Nat) (b : Bool) :
    run (initial m b) (depth m+11) (headSite (depth m)-1)=true ∧
    run (initial m b) (depth m+12) (headSite (depth m))=false := by
  rw [untouched m b _ _ (by dsimp [delay,ray,headSite];omega),
    untouched m b _ _ (by dsimp [delay,ray,headSite];omega),
    headSite,show (48:Int)+104*↑(depth m)-1=47+104*↑(depth m) by omega]
  cases b with
  | true => exact Relay.physical _
  | false => exact ⟨(Relay.rejected m).1,(Relay.rejected m).2.1⟩

def changed (m : Nat) :=
  Copy.flip (run (initial m true) (depth m+12)) (headSite (depth m))

private theorem flipJoin (x : Row) (v : Int) (d : Nat) (hi : ray d<v) :
    Copy.flip (join x d) v=join (Copy.flip x v) d := by
  funext i
  simp only [Copy.flip,join]
  split <;> split <;> first | rfl | omega

private def ref := 0x370093e9f4fc78

theorem edited (m : Nat) :
    changed m=join (run (Rounds.install (8*depth m) ref) 1) (remaining (depth m)) := by
  rw [changed,installed,flipJoin _ _ _ (by dsimp [ray,headSite];omega),
    show headSite (depth m)=site (8*depth m)+39 by dsimp [site,headSite];omega]
  exact congrArg (fun x => join x (remaining (depth m))) (Relay.predecessor (8*depth m) m)

theorem indispensable (m : Nat) : ¬rings (changed m) := by
  have z := Rounds.armed (8*depth m) (y:=ref) (by decide)
  rw [edited]
  apply late z (by dsimp [depth];omega)
  · dsimp [aligned,remaining]
    omega
  intro s hs
  cases s with
  | zero => exact z.1.quiet (by dsimp [site];omega) (by dsimp [site];omega)
  | succ s =>
    rw [Nat.add_comm,run_add]
    have e : run (Rounds.install (8*depth m) ref) 1=Relay.edited (8*depth m) m :=
      (Relay.predecessor _ _).symm
    rw [e]
    exact (Relay.difference _ _).2.2 _ (by dsimp [remaining] at hs;omega)

theorem recurrent (m : Nat) (b : Bool) (k : Nat) (a : 11*k+1≤depth m+12) :
    pulse (run (initial m b) (11*k+1)) ∧ ¬lit (run (initial m b) (11*k+1)) := by
  rw [initial,countdown (by dsimp [delay];omega) (fun s hs => prior _ _ _ (by omega))]
  exact rejected (prior _ _ _ a) (by dsimp [delay];omega) (by dsimp [delay];omega)

end Rule30.ForwardLoom.Valve
