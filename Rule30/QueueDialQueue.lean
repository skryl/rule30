import Rule30.QueueDialGuard

/-!
One literal header. On 1 the first deletion leaves exactly the
appendant 10, with its generated head marked. On 10 the machine
keeps appending a new 10 every two deletions. We compare actual
Queue launches with a word detector which does not know their dates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial
open Tower.Sentry.Canal
open Fast (Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Compass.Pulse (Word)
open Flare.Focus.Path (state successor live)

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true,false] else []⟩
def target : Plan.Target :=
  ⟨program,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true,false] else ([] : Word)).length≤2
    split <;> simp⟩

def tape (more : Bool) : Word := if more then [true,false] else [true]
def code (prep : Bool) := encode (fun _ => -492) (fun w => pack prep (decide (1<w.length)))
def initial (more : Bool) := CTS.initial program (tape more)
def current (more : Bool) := state program (tape more)
def elapsed (more : Bool) := Binary.elapsed program (tape more)

variable (prep more : Bool)

theorem placed : (code prep).row (tape more)=start prep more := by
  rw [code,Tower.Sentry.Canal.encoded]
  cases more <;> rfl

def sender : Clock where
  x := start prep more
  d := -12
  P := 1
  E := Binary.age 0 (tape more)
  B := fun j => witness (-492) (-12) (2^j)
  H := (east prep more).returns (k:=5) (by cases more <;> decide +kernel)
  L := by
    intro j
    rw [Nat.one_mul]
    exact (lower _ _ _).changed (-12) j

theorem loaded : Binary.Loaded (sender prep more) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (rays more).testBit (5+i.val))=Fast.raw program := by
    cases more <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←east prep more]
  change start prep more (-12+↑i.val)=_
  congr 1
  omega

theorem addresses : (sender prep more).tap 1 = -16 ∧ (sender prep more).tap 2 = -17 := by
  constructor
  · exact (sender prep more).locate ((east prep more).higher 1) 1
      (by change Ray.walk (rays more >>> 1) (1*2^1)=_
          cases more <;> decide +kernel)
  exact (sender prep more).locate (east prep more) 2
    (by change Ray.walk (rays more) (1*2^2)=_
        cases more <;> decide +kernel)

theorem heads : (sender prep more).x ((sender prep more).tap 1)=true ∧
    (sender prep more).x ((sender prep more).tap 2)=more := by
  rw [(addresses prep more).1,(addresses prep more).2]
  have a := east prep more 1
  have b := east prep more 0
  cases more
  · exact ⟨a,b⟩
  exact ⟨a,b⟩

/-- The second address carries the literal head at every matched
age of command one, for either root and any candidate tail. Only
some of these ages are genuine launches. -/
theorem literalHead (b : Bool) (w : Word) (n : Nat)
    (h : (sender prep more).E+n=Binary.age 1 (b::w)) :
    (sender prep more).row n ((sender prep more).tap 2)=b := by
  let u : Nat := if more then 1 else 5
  have z : (sender prep more).row u ((sender prep more).tap 2)=false := by
    rw [(addresses prep more).2]
    have a := (east prep more).run u 0
    rw [Int.natCast_zero,Int.add_zero] at a
    change Ruler.frame (start prep more) (1*u) (-17)=false
    rw [Nat.one_mul,a]
    unfold u
    cases more <;> decide +kernel
  have v : n=u+2^2*(b.toNat+2*Binary.body w) := by
    change Binary.age 0 (tape more)+n=_ at h
    rw [Binary.age,Binary.age,Binary.body] at h
    unfold u
    cases more <;> simp [tape,Binary.body,Bool.toNat] at h ⊢ <;> omega
  rw [v,Fast.Clock.stride,z,Bool.false_xor]
  cases b <;> simp [Bool.toNat] <;> omega

theorem advance (i : Nat) (l : live program (tape more) (i+1)) :
    let q := sender prep more
    let x := current more i
    let u := elapsed more i
    Binary.State q x u ∧ Binary.parse q 2 (q.row u) i x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,Binary.Move q [2,0] (q.row u) d ↔ d=t) ∧
      u+t=elapsed more (i+1) ∧ Binary.State q (CTS.next x) (u+t) :=
  Binary.move (loaded prep more) rfl l

theorem recorded (i : Nat) :
    Binary.Report (sender prep more) [2,0] 1 i 0 ↔ target.marked (current more i) :=
  (Binary.markedStep (sender prep more) (p:=target) (loaded prep more)
    (Binary.start _ (p:=program) (w:=tape more) rfl) i).symm

theorem cycle (j : Nat) :
    current true (2*j)=initial true ∧ current true (2*j+1)=CTS.next (initial true) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have u : current true (2*(j+1))=initial true := by
      rw [Nat.mul_succ,show 2*j+2=2*j+1+1 from rfl,current,successor,←current,ih.2]
      rfl
    exact ⟨u,by rw [current,successor,←current,u]⟩

theorem productive (j : Nat) :
    let a := current true (2*j)
    let b := current true (2*j+1)
    a.tape=[true,false] ∧ program.rules a.phase=[true,false] ∧
      b.tape=[false,true,false] ∧ b.phase=target.mark :=
  by rw [(cycle j).1,(cycle j).2]; exact ⟨rfl,rfl,rfl,rfl⟩

theorem continuing (i : Nat) :
    ¬CTS.halted (current true i) ∧ ¬target.marked (current true i) := by
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
  · rw [e,(cycle _).1]
    exact ⟨fun h => List.cons_ne_nil _ _ h,
      fun a => (by decide : (0:Nat)≠1) (congrArg Fin.val a.1)⟩
  rw [e,(cycle _).2]
  exact ⟨fun h => List.cons_ne_nil _ _ h,
    fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

theorem continuingLive (i : Nat) : live program (tape true) i :=
  fun j _ => (continuing j).1

theorem generated :
    (initial false).tape=[true] ∧
    (current false 1).tape=program.rules (initial false).phase ∧
    (current false 1).tape=[true,false] ∧ target.marked (current false 1) ∧
    CTS.halted (current false 3) := ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem dates : elapsed false 1=17 ∧ elapsed true 1=33 := by decide +kernel

/-- The genuine first step, its generated head, and the first guard
end coincide. The tick, phase and position are consequences. -/
theorem contact :
    let q := sender prep false
    (∀ d,Binary.Move q [2,0] (q.row 0) d ↔ d=17) ∧
    Binary.State q (current false 1) 17 ∧
    Binary.parse q 2 (q.row 17) 1 [true,false]=true ∧
    Binary.Mark q [2,0] 1 (q.row 17) ∧
    q.tap 2 + 17 = 0 ∧ q.row 17 (q.tap 2)=true ∧ first q.x 17 := by
  have l : live program (tape false) 2 := by
    intro i h e
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases e
  obtain ⟨_,_,t,_,p,v,w⟩ := advance prep false 0 (fun i h => l i (by omega))
  rw [dates.1,show elapsed false 0=0 by rfl,Nat.zero_add] at v
  subst t
  have z := advance prep false 1 l
  dsimp only at z ⊢
  rw [dates.1] at z
  refine ⟨p,z.1,z.2.1,(Binary.marked _ (p:=target) z.1).mp generated.2.2.2.1,
    ?_,?_,fire _⟩
  · rw [(addresses prep false).2]
    decide
  exact literalHead prep false true [false] 17 rfl

theorem lowContact :
    let q := sender prep true
    (∀ d,Binary.Move q [2,0] (q.row 0) d ↔ d=33) ∧
    Binary.parse q 2 (q.row 33) 1 [false,true,false]=true ∧
    q.tap 2+33=16 ∧ q.row 33 (q.tap 2)=false ∧ ∀ t, ¬alarm q.x t := by
  obtain ⟨_,_,t,_,p,v,_⟩ := advance prep true 0 (continuingLive _)
  rw [dates.2,show elapsed true 0=0 by rfl,Nat.zero_add] at v
  subst t
  have z := (advance prep true 1 (continuingLive _)).2.1
  rw [dates.2] at z
  exact ⟨p,z,by rw [(addresses prep true).2]; decide,
    literalHead prep true false [true,false] 33 rfl,never prep⟩

theorem exactSignal :
    ((∃ t, alarm (start prep more) t) ↔ Halts CTS.next target.marked (initial more)) ∧
    ((∃ t, alarm (start prep more) t) ↔ Halts CTS.next CTS.halted (initial more)) ∧
    ((∃ t, alarm (start prep more) t) ↔ ∃ i,Binary.Report (sender prep more) [2,0] 1 i 0) := by
  cases more with
  | false =>
    have h := Exists.intro (p:=alarm (start prep false)) 17 (fire prep).1
    exact ⟨iff_of_true h ⟨1,generated.2.2.2.1⟩,iff_of_true h ⟨3,generated.2.2.2.2⟩,
      iff_of_true h ⟨1,(recorded prep false 1).mpr generated.2.2.2.1⟩⟩
  | true =>
    have h : ¬∃ t,alarm (start prep true) t := fun ⟨t,q⟩ => never prep t q
    exact ⟨iff_of_false h (fun ⟨i,q⟩ => (continuing i).2 q),
      iff_of_false h (fun ⟨i,q⟩ => (continuing i).1 q),
      iff_of_false h (fun ⟨i,q⟩ => (continuing i).2 ((recorded prep true i).mp q))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial
