import Rule30.BobbinRelayRailStack

/-!
After any number L of frames, all L generated triples reappear in
reverse order. They fire OR or NOR exactly one forward tick later.
These are moving sites on a sparse schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
open RingScan
set_option Elab.async false

def source (p : Pair) (f : Frames) := row (seed (encode p) (program f))
def write (j : Nat) := time (mark j)
def apex (L : Nat) := time (14*L)
def pop (L j : Nat) := apex L + (42*(L-1-j)+24)

def cells (x : Row) (t atTick r : Nat) : Bits :=
  (run x t (↑atTick-↑r),run x t (↑atTick-↑(r+1 : Nat)),run x t (↑atTick-↑(r+2 : Nat)))

def result (x : Row) (t atTick r : Nat) : Bool :=
  run x (t+1) (↑atTick-↑(r+1 : Nat))

def gate (z : Bits) := z.2.2 ^^ (z.1 || z.2.1)

theorem consumes (x : Row) (t atTick r : Nat) :
    result x t atTick r=gate (cells x t atTick r) := by
  rw [result,run,Rule30.step,localRule,gate,cells]
  rw [show (↑atTick-↑(r+1 : Nat):Int)-1=↑atTick-↑(r+2 : Nat) by omega,
    show (↑atTick-↑(r+1 : Nat):Int)+1=↑atTick-↑r by omega]
  exact congrArg (_ ^^ ·) (Bool.or_comm _ _)

theorem popDate {j L : Nat} (l : j<L) :
    pop L j=date (width (14*L)) (3*mark j) := by
  have h : width (14*L)<2^width (14*L) := Nat.lt_two_pow_self
  unfold pop apex time date mark width at *
  omega

theorem delay {j L : Nat} (l : j+1<L) :
    pop L j=pop L (j+1)+42 := by unfold pop;omega

theorem later {j L : Nat} (l : j<L) : write j<pop L j := by
  rw [popDate l,write,time]
  have h : width (mark j)<width (14*L) := by unfold width mark;omega
  exact (Rec.elapsed dark _ _ (3*mark j) 0 0
    (by unfold width;omega) h (by unfold width;omega)).1

theorem bounds (f : Frames) (j : Nat) : ray f j+2<width (mark j) := by
  unfold ray width off
  split <;> omega

theorem present (p : Pair) (f : Frames) (j d : Nat) (h : width (mark j)≤d) :
    let t := date d (3*mark j)
    cells (source p f) t t (ray f j)=record p f j := by
  let x := seed (encode p) (program f)
  have e (i : Nat) (l : i<d) :
      run (source p f) (date d (3*mark j)) (↑(date d (3*mark j))-↑i)=
        passes x (3*mark j) i := by
    have enough : 3*mark j≤d := by unfold width at *;omega
    simpa only [source,atTime,Cascade.frame,Int.zero_add] using observe x d _ i enough l
  have b := bounds f j
  dsimp only
  rw [cells,e _ (by omega),e _ (by omega),e _ (by omega)]
  exact stored p f j

theorem original (p : Pair) (f : Frames) (j : Nat) :
    cells (source p f) (write j) (write j) (ray f j)=record p f j :=
  present _ _ _ _ (Nat.le_refl _)

theorem replay (p : Pair) (f : Frames) {j L : Nat} (l : j<L) :
    cells (source p f) (pop L j) (pop L j) (ray f j)=record p f j := by
  rw [popDate l]
  exact present _ _ _ _ (by unfold width mark;omega)

theorem fire (p : Pair) (f : Frames) {j L : Nat} (l : j<L) :
    result (source p f) (pop L j) (pop L j) (ray f j)=gate (record p f j) := by
  rw [consumes,replay _ _ l]

theorem survives (p : Pair) (f : Frames) {j L : Nat} (l : j<L) :
    write j<pop L j ∧
    cells (source p f) (pop L j) (pop L j) (ray f j)=
      cells (source p f) (write j) (write j) (ray f j) ∧
    result (source p f) (pop L j) (pop L j) (ray f j)=
      gate (cells (source p f) (write j) (write j) (ray f j)) := by
  rw [original,replay _ _ l,fire _ _ l]
  exact ⟨later l,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
