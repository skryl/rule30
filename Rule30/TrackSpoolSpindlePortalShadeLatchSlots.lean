import Rule30.TrackSpoolSpindlePortalShadeLatchMap

/-!
On the ordinary finite board, every 47 ticks a new pair becomes
available for the following 68-ray command. The schedule depends
only on the number of input records and the number of commands.
The optional intervention result uses a separate altered orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
variable {q : State}
variable {g u : List Op} {swap : Bool} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def slots : List Map → List Op
  | [] => []
  | f::v => compile f++slots v

def update : List Map → State → State
  | [],q => q
  | f::v,q => update v (f q)

theorem joinEval (g u : List Op) (q : State) :
    eval (g++u) q=eval u (eval g q) := by
  induction g generalizing q with
  | nil => rfl
  | cons c g ih =>
    rw [List.cons_append,eval,eval,ih]

theorem joinSlots (h v : List Map) : slots (h++v)=slots h++slots v := by
  induction h with
  | nil => rfl
  | cons f h ih =>
    rw [List.cons_append,slots,slots,ih,List.append_assoc]

theorem compileSlots (h : List Map) :
    width (slots h)=68*h.length ∧ ticks (slots h)=47*h.length ∧
    ∀q,eval (slots h) q=update h q := by
  induction h with
  | nil => exact ⟨rfl,rfl,fun _=>rfl⟩
  | cons f h ih =>
    obtain ⟨w,t,u⟩ := correct f
    obtain ⟨r,s⟩ := (splitCode (compile f) (slots h) (fun _=>false)).2
    rw [slots,List.length_cons,r,s,w,t,ih.1,ih.2.1]
    refine ⟨by omega,by omega,fun q=>?_⟩
    rw [joinEval,u,ih.2.2,update]

def whenAt (m k : Nat) := 161+495*m+47*k
def whereAt (m k : Nat) := 219+713*m+68*k
def stateAt (z : List Bool) (swap : Bool) (h : List Map) :=
  update h ((inputState z).layout swap)

theorem geometry (m : Nat) (h : List Map) :
    date m (slots h)=whenAt m h.length ∧ site m (slots h)=whereAt m h.length ∧
    size m (slots h)=224+713*m+68*h.length := by
  have p := compileSlots h
  unfold size site date whenAt whereAt base age
  omega

theorem useAt (z : List Bool) (swap : Bool) (h v : List Map) :
    let n := whereAt z.length h.length
    let t := whenAt z.length h.length
    let p := stateAt z swap h
    let x := cell z swap (slots (h++v))
    x t n=p.lo ∧ x t (n+4)=p.hi := by
  have q := actual z swap (slots h) (slots v)
  dsimp only [reached] at q
  rw [←joinSlots,(compileSlots h).2.2,(geometry z.length h).1,(geometry z.length h).2.1] at q
  exact q

theorem changeAt (z : List Bool) (swap : Bool) (h v : List Map) (a : Bool) :
    let n := whereAt z.length (h++v).length
    let p := update v (flip (stateAt z swap h) a)
    let y := trial z swap (slots h) (slots v) a
    let t := whenAt z.length (h++v).length
    let read (j : Nat) := Rule30.run y (47*v.length) (↑t-↑j)
    read n=p.lo ∧ read (n+4)=p.hi := by
  have q := outcome z swap (slots h) (slots v) a
  dsimp only [altered,reached] at q
  rw [←joinSlots,(compileSlots h).2.2,(compileSlots v).2.2,
    (geometry z.length (h++v)).1,(geometry z.length (h++v)).2.1,(compileSlots v).2.1] at q
  exact q

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
