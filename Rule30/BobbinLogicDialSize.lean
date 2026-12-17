import Rule30.BobbinLogicDialSource

/-! Input accounting for the uncompressed template. Every extra operand
pulse adds exactly one 30-bit literal record in every generator copy. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Action (rep)
open Drift (flat)
set_option Elab.async false

def sites : Form → Nat
  | .pulse => 1
  | .literal _ => 0
  | .join a b => sites a + sites b

def stores : Form → Nat
  | .pulse => 0
  | .literal _ => 1
  | .join a b => stores a + stores b

def ink : Form → Nat
  | .pulse => 0
  | .literal w => w.length
  | .join a b => ink a + ink b

theorem extra (r m n : Nat) (f : Form) :
    (install r m n f).length = (install r 0 0 f).length + sites f * (m+n) := by
  induction f with
  | literal w => simp [install,sites]
  | pulse =>
    simp only [sites,install,offer,load,List.length_append,pair_size,Nat.one_mul]
    omega
  | join a b i j =>
    rw [sites,Nat.add_mul,install,install,List.length_append,List.length_append,i,j]
    omega

theorem price (r m n : Nat) (f : Form) :
    (install r m n f).length ≤ sites f * (120*(3*r+25)^3 + m+n+301) +
      stores f * (30*(3*r+25)^3) + 30*ink f := by
  induction f with
  | literal w =>
    have g := Drift.deposit_size (6*r+49) w
    rw [show (6*r+49+1)/2 = 3*r+25 by omega, Drift.price, if_neg (by omega)] at g
    simpa only [sites,install,stores,ink,Nat.zero_mul,Nat.one_mul,Nat.zero_add] using g
  | pulse =>
    have h := budget r 2 [] m n
    rw [List.length_nil,Nat.mul_zero,Nat.add_zero] at h
    rw [sites,install,stores,ink,Nat.zero_mul,Nat.one_mul,Nat.mul_zero,
      Nat.add_zero,Nat.add_zero]
    omega
  | join a b i j =>
    rw [sites,stores,ink,install,List.length_append,Nat.add_mul,Nat.add_mul,Nat.mul_add 30]
    omega

theorem inventory (u : Rows) (k : Nat) :
    sites (stream k u) = 50*k ∧ stores (stream k u) = 35*k+1 := by
  induction k generalizing u with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun p => (u p).tail)
    rw [stream,sites,stores,a,b,show sites (unit u) = 50 by rfl,
      show stores (unit u) = 35 by rfl]
    omega

theorem table_size (c : Menu) :
    sites (table c) = 50*width (command c) ∧ stores (table c) = 35*width (command c)+2 := by
  rw [table,sites,stores,(inventory ..).1,(inventory ..).2,
    show sites (constant _) = 0 by rfl,show stores (constant _) = 1 by rfl]
  omega

theorem length (r m n : Nat) (c : Menu) :
    (input r c m n).length = (input r c 0 0).length + 1500*width (command c)*(m+n) := by
  have f (l h : Nat) : (input r c l h).length = 30*(tape r c l h).length + 16 := by
    rw [input,Spool.input,Fifo.load.length,List.length_append,Spool.sizePack,
      show Spool.endPiece.length = 3 by rfl]
    omega
  rw [f,f,tape,extra,(table_size c).1,Nat.mul_add,Nat.add_right_comm _ _ 16,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
