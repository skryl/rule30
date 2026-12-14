import Rule30.TransitPanelInstall

/-!
A concrete repeating pair of instructions. The first writes the XOR
of its two changing operands into D. The second uses this result
twice, to change E and to control an AND into G. Every lower triple
occurs within sixteen visits from every initialization.
-/
namespace Rule30.Transit.Panel.Pair
open Ruler

def upper : Program :=
  ⟨Gate.id, fun _ => ⟨⟨true,id,fun a b => a ^^ b⟩,fun a b => a && !b⟩⟩

def lower : Program :=
  ⟨Gate.id, fun _ => ⟨⟨false,id,fun a b => a && b⟩,fun a b => a ^^ b⟩⟩

theorem upper_loop : Loop upper 1 := fun _ => rfl
theorem lower_loop : Loop lower 1 := fun _ => rfl

structure State where
  a : Bool
  b : Bool
  d : Bool
  e : Bool
  g : Bool
  deriving DecidableEq

def State.high (s : State) : Data := ⟨s.a,s.b,s.d⟩
def State.low (s : State) : Data := ⟨s.d,s.e,s.g⟩

def State.next (s : State) : State :=
  ⟨!s.a,s.b ^^ s.a,s.d ^^ (s.a ^^ s.b),s.e ^^ s.d,s.g ^^ (s.d && s.e)⟩

def State.iter (s : State) : Nat → State
  | 0 => s
  | n+1 => (s.iter n).next

set_option maxHeartbeats 1000000 in
private theorem check : ∀ a b d e g x y z : Bool,
    ¬∀ n : Fin 16, ((State.mk a b d e g).iter n.val).low≠Data.mk x y z := by decide +kernel

theorem State.all (s : State) (u : Data) : ∃ n : Fin 16, (s.iter n.val).low=u := by
  apply Classical.byContradiction
  intro h
  exact check s.a s.b s.d s.e s.g u.a u.b u.d (fun n v => h ⟨n,v⟩)

variable (v : Bridge) (y : Row) (n : Nat)

def top := v.first+v.up.load upper (n+1)
def bottom := v.receive upper lower n

def current : State :=
  let a := frame y (top v n)
  let b := frame y (bottom v n)
  ⟨a (v.j+3),a (v.j+2),b v.j,b (v.j-1),b (v.j-3)⟩

theorem low : (current v y n).low=read (frame y (bottom v n)) v.j := rfl

variable {v y}

theorem high (h : v.Ready y) :
    (current v y n).high=(upper.state (n+1)).act (v.entry y) := by
  have a := h.upper.input upper (n+1)
  rw [v.high.2.1,← add] at a
  have z := h.write upper n
  rw [← h.handoff upper lower n] at z
  have u := congrArg Data.a a
  have w := congrArg Data.b a
  change frame y (top v n) (v.j+3)=_ at u
  change frame y (top v n) (v.j+3-1)=_ at w
  rw [show v.j+3-1=v.j+2 by omega] at w
  change frame y (bottom v n) v.j=_ at z
  rw [current,State.high]
  simp only [u,w,z,Bridge.entry]

theorem circuit (h : v.Ready y) :
    let s := current v y n
    frame y (v.send upper n) v.j=s.d ∧
      read (frame y (v.answer upper lower n)) v.j=(current v y (n+1)).low ∧
      current v y (n+1)=s.next := by
  have a := high n h
  have b := high (n+1) h
  rw [Program.next _ (n+1),Gate.composed,← a] at b
  have z := h.handoff upper lower n
  have q := h.operate upper lower n
  dsimp only [Bridge.Result] at q
  have e : (current v y (n+1)).low=read (frame y (v.answer upper lower n)) v.j := q.2
  rw [← z,← e] at q
  refine ⟨z.symm,e.symm,?_⟩
  have u := congrArg Data.a b
  have w := congrArg Data.b b
  have d := congrArg Data.d b
  have first : (current v y (n+1)).a= !(current v y n).a := by
    simpa only [State.high,upper,Gate.act,Bool.xor_true] using u
  have second : (current v y (n+1)).b=((current v y n).b ^^ (current v y n).a) := w
  have third : (current v y (n+1)).d=
      ((current v y n).d ^^ ((current v y n).a ^^ (current v y n).b)) := d
  have fourth : (current v y (n+1)).e=((current v y n).e ^^ (current v y n).d) := q.1.1
  have fifth : (current v y (n+1)).g=
      ((current v y n).g ^^ ((current v y n).d && (current v y n).e)) := q.1.2
  rw [State.next,← first,← second,← third,← fourth,← fifth]

theorem forever (h : v.Ready y) :
    current v y n=(current v y 0).iter n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(circuit n h).2.2,ih,State.iter]

theorem all (h : v.Ready y) (u : Data) :
    ∃ n : Fin 16, read (frame y (bottom v n.val)) v.j=u := by
  obtain ⟨n,z⟩ := (current v y 0).all u
  exact ⟨n,by rw [← low,forever _ h,z]⟩

end Rule30.Transit.Panel.Pair
