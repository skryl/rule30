import Rule30.QuickWaveFlight
import Rule30.QuickProgram

/-!
Eight transmitting layouts and two receiver polarities implement
all 16 two-input operations. A and B always occupy the same pair
of raw cells for a given distance. The transmitted bit is a choice
between the leading edge of a wave and a region of untouched tile.
-/
namespace Rule30.Quick.Seven.Jump

abbrev Form := Fin 8

def select (g : Fin 16) : Form :=
  if h : g.val<8 then ⟨g.val,h⟩ else ⟨15-g.val,by omega⟩

def carrier (f : Form) := if f.val<6 then 15-f.val else f.val
def pulse (f : Form) (a b : Bool) := (carrier f).testBit (a.toNat+2*b.toNat)
def positive (g : Fin 16) := carrier (select g)==g.val
def read (s p : Bool) := if s then p else !p

theorem valid : ∀ g : Fin 16, ∀ a b : Bool,
    read (positive g) (pulse (select g) a b)=Program.value g a b := by decide +kernel

def patch (f : Form) : Nat :=
  match f.val with
  | 0 => 0x120d15 | 1 => 0x13d0f7 | 2 => 0x511a78 | 3 => 0x527d37
  | 4 => 0x42cf22 | 5 => 0x5212ea | 6 => 0x177d37 | _ => 0x01b178

def mask (f : Form) (a b : Bool) :=
  patch f ^^^ (a.toNat <<< 19) ^^^ (b.toNat <<< 21)

abbrev Cert := Nat × Nat × Nat

def cert (f : Form) (a b : Bool) : Cert :=
  let cells : Cert × Cert × Cert × Cert := match f.val with
    | 0 => ((42,58,4),(112,57,7),(112,57,7),(112,57,7))
    | 1 => ((441,56,36),(112,57,29),(182,56,29),(112,57,29))
    | 2 => ((112,57,0),(868,54,21),(112,57,34),(182,56,2))
    | 3 => ((511,57,7),(672,56,21),(112,57,16),(112,57,3))
    | 4 => ((42,58,16),(182,56,29),(462,55,29),(182,56,2))
    | 5 => ((504,56,16),(112,57,7),(504,56,13),(182,56,2))
    | 6 => ((889,53,35),(182,56,7),(182,56,7),(609,56,29))
    | _ => ((182,56,7),(182,56,7),(182,56,38),(742,54,38))
  if b then (if a then cells.2.2.2 else cells.2.2.1)
  else if a then cells.2.1 else cells.1

abbrev Good (f : Form) (a b : Bool) :=
  let c := cert f a b
  let d := c.1+70*(c.2.1+2)
  Launch 60 (mask f a b) c.1 c.2.1 c.2.2 ∧ c.1≤890 ∧
    (if pulse f a b then d=4242 else 4242+140<d)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem certified : ∀ f : Form, ∀ a b : Bool, Good f a b := by decide +kernel

def source (n : Nat) (f : Form) (a b : Bool) := launch (offset 60 n) (mask f a b)
def time (n : Nat) := 4242+70*n
def front (p : Bool) := if p then 0x1a52ae3 else 0x21d443

structure Window (x : Row) (d : Nat) (p : Bool) : Prop where
  left : ∀ i≤(0:Int), x i=base 0 i
  quiet : ∀ i<d, ¬Watched.alarm.fires (run x i)
  clear : ∀ i<d, Clear (run x i)
  payload : ∀ i : Nat, i<25 → run x d (1+↑i)=(front p).testBit i

private theorem off (d : Nat) (e : d%7=0) (i : Nat) (h : i<25) :
    base d (1+↑i)=(front false).testBit i := by
  rw [base,e]
  exact (show ∀ j : Fin 25, base 0 (1+↑j.val)=(front false).testBit j.val by
    decide +kernel) ⟨i,h⟩

private theorem on (x : Row) (h : Seen strip0 x (-15) 0) (i : Nat) (l : i<25) :
    x (1+↑i)=(front true).testBit i := by
  rw [show (1:Int)+↑i= -15+↑(16+i:Nat) by omega,h.inside _ (by change _<47;omega)]
  exact (show ∀ j : Fin 25, strip0.bits.testBit (16+j.val)=(front true).testBit j.val by
    decide +kernel) ⟨i,l⟩

theorem prepared (n : Nat) (f : Form) (a b : Bool) :
    Window (source n f a b) (time n) (pulse f a b) := by
  have l : Loaded (source n f a b) 60 n (mask f a b) := fun _ _ => rfl
  let c := cert f a b
  obtain ⟨r,s,u⟩ := certified f a b
  have g := l.flight r (by unfold offset;omega)
  have p := l.first r
  let d := c.1+70*(n+c.2.1+2)
  change Flight _ d at g
  have same : time n≤d := by
    dsimp only [time,d,c]
    split at u <;>omega
  refine ⟨?_,?_,fun _ e => g.1 _ (by omega),?_⟩
  · intro i hi
    rw [source,launch,signal,if_pos (by unfold offset;omega),Bool.xor_false]
  · intro j hj
    apply p.2
    unfold d c at same
    omega
  intro i hi
  cases e : pulse f a b with
  | false =>
    rw [e,if_neg (by decide)] at u
    rw [g.2.1 (time n) (by unfold time d c;omega) _ (by omega)]
    exact off _ (by unfold time;omega) _ hi
  | true =>
    rw [e,if_pos rfl] at u
    rw [show time n=d by unfold time d c;omega]
    exact on _ g.2.2.1 _ hi

end Rule30.Quick.Seven.Jump
