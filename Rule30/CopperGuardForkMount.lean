import Rule30.CopperGuardForkEncoding

/-!
The external word is the flag followed by the source tape. The
loader chooses all receiver parameters from the program and tape,
before considering the flag. Only the compiler's literal input
word depends on the flag.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Binary (age)
open Queue.Tower.Sentry.Canal (wall)
open Watched (alarm)

def residual (p : Program) (w : Word) :=
  age (stop p w) []-age (index p w) (output p w false)

def socket (p : Program) (w : Word) : Socket :=
  ⟨program p,index p w,delay p w,residual p w⟩

def encoding (p : Program) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start v := (socket p v.tail).floor+1
  data v := (socket p v.tail).patch (input p v.tail (v.headD false))

variable (p : Program) (w : Word) (b : Bool)

def initial := (encoding p).row (b::w)
def whenAt := (socket p w).time (input p w b)

theorem geometry :
    (encoding p).start (b::w)=(socket p w).floor+1 ∧
    ((encoding p).data (b::w)).length=(socket p w).cells :=
  ⟨rfl,List.length_ofFn⟩

theorem raw : initial p w b=(socket p w).encoding.row (input p w b) := by
  funext i
  simp only [initial,Encoding.row,encoding,Socket.encoding,List.tail_cons,List.headD_cons]

theorem installed : initial p w b=(socket p w).start (input p w b) :=
  (raw p w b).trans ((socket p w).installed _)

theorem meets : (socket p w).Meets (input p w b) b := by
  refine ⟨ready p w b, true::blocks (record p) w,?_,launch p w b⟩
  change (current p w b (index p w)).tape=_
  rw [generated];rfl

theorem physical (t : Nat) (i : Int) :
    let q := socket p w
    Ruler.frame (initial p w b) t (i-q.station)=Ruler.frame (q.seed (input p w b)) t i :=
  by rw [raw];exact (socket p w).physical _ _ _

theorem first :
    let q := socket p w
    let c := q.sender (input p w b)
    whenAt p w b (index p w)=q.tick ∧
    q.reads (input p w b) (index p w) ∧
    c.row q.elapsed (c.tap (index p w+1))=b ∧
    run (initial p w b) q.tick q.origin=b := by
  obtain ⟨a,d,r⟩ := (socket p w).event (meets p w b)
  exact ⟨d,a,r,by rw [installed];exact (socket p w).capture (meets p w b)⟩

theorem second :
    let q := socket p w
    q.reads (input p w b) (send p w) ∧
    (current p w b (send p w)).tape=shift b++encode w ∧
    q.tick<whenAt p w b (send p w) := by
  refine ⟨(socket p w).genuine _ (through p w b),by rw [dispatch];rfl,?_⟩
  rw [←(first p w b).1]
  exact (socket p w).earlier _ (through p w b) (by unfold send cycle;omega)

theorem report : Watched.Control.First (initial p w false) (socket p w).due := by
  rw [installed]
  exact (socket p w).firstReport (meets p w false)

theorem silent (t : Nat) : ¬alarm.fires (run (initial p w true) t) := by
  rw [installed]
  exact (socket p w).never (meets p w true) _

theorem alarmIff : alarm.eventually (initial p w b) ↔ b=false := by
  rw [installed]
  exact (socket p w).clocked (meets p w b)

theorem swap :
    let q := socket p w
    Copper.flip (run (initial p w b) q.tick) q.origin=run (initial p w (!b)) q.tick := by
  dsimp only
  funext i
  rw [Copper.flip]
  split
  · rename_i h
    rw [h,(first p w b).2.2.2,(first p w (!b)).2.2.2]
  rename_i h
  rw [installed,installed]
  have z := (socket p w).cross (u:=input p w false) (v:=input p w true) (gap p w) i h
  cases b
  · exact z.symm
  exact z

end Rule30.Copper.GuardFork
