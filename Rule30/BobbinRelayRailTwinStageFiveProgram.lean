import Rule30.BobbinRelayRailTwinStageFiveRun

/-!
The four-site register implements every permutation of its five
states in positive time. Reuse the earlier permutation certificate
by expanding its abstract generators into three or four commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

abbrev Block := List Op

def apply : Block → State → State
  | [],a => a
  | o::w,a => apply w (o.eval a)

def ticks : Block → Nat
  | [] => 0
  | o::w => o.ticks+ticks w

def span : Block → Nat
  | [] => 0
  | o::w => o.width+span w

def load : Block → Tape → Tape
  | [],s => s
  | o::w,s => o.load (load w s)

variable {x s : Tape} {n : Nat} {a : State}

theorem run (w : Block) (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=load w s) :
    Holds (steps x (ticks w)) (n+span w) (apply w a) ∧
    drop (steps x (ticks w)) (n+span w+4)=s := by
  induction w generalizing n x a with
  | nil => exact ⟨h,d⟩
  | cons o w ih =>
    obtain ⟨u,e⟩ := execute (o:=o) (s:=load w s) hn h d
    rw [ticks,span,apply,steps_add,←Nat.add_assoc]
    exact ih (by omega) u e

theorem append (u v : Block) (b : State) : apply (u++v) b=apply v (apply u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons o u ih => exact ih _

def macroOp : Bool → Block
  | false => [.turn,.tri,.swap]
  | true => [.tri,.tri,.swap,.turn]

theorem generator (b : Bool) (a : State) : apply (macroOp b) a=Rail.act b a := by
  decide +revert +kernel

def expand : Rail.Word → Block
  | [] => []
  | b::w => macroOp b ++ expand w

theorem expands (w : Rail.Word) (a : State) : apply (expand w) a=Rail.eval w a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [expand,append,generator,ih];rfl

theorem size (w : Rail.Word) : ticks (expand w)≤49*w.length ∧ span (expand w)≤71*w.length := by
  induction w with
  | nil => exact ⟨by decide,by decide⟩
  | cons b w ih =>
    rw [List.length_cons]
    cases b
    · change 13+(12+(12+ticks (expand w)))≤_ ∧ 19+(17+(18+span (expand w)))≤_
      omega
    · change 12+(12+(12+(13+ticks (expand w))))≤_ ∧ 17+(17+(18+(19+span (expand w))))≤_
      omega

def compile (g : State → State) := expand (Rail.compile g)

theorem full (g : State → State) (inj : Rail.OneToOne g) :
    ticks (compile g)≤392 ∧ span (compile g)≤568 ∧ ∀a,apply (compile g) a=g a := by
  obtain ⟨l,e⟩ := Rail.full g inj
  have z := size (Rail.compile g)
  unfold compile
  exact ⟨by omega,by omega,fun a => (expands _ _).trans (e a)⟩

theorem permute (g : State → State) (inj : Rail.OneToOne g)
    (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=load (compile g) s) :
    Holds (steps x (ticks (compile g))) (n+span (compile g)) (g a) ∧
    drop (steps x (ticks (compile g))) (n+span (compile g)+4)=s := by
  have e := run (compile g) hn h d
  rw [(full g inj).2.2] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
