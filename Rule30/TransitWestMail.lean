import Rule30.TransitWestWait

/-!
One fixed finite program with no upper bound on the delay of its
input. For every aligned arrival the entire program runs, driven by
the actual message. For blank right tails all launch and result
addresses can be reused indefinitely on the unmodified orbit.
-/
namespace Rule30.Transit.West.Wait
open Ruler (frame)
open Carrier (ray)
open Gates (Instruction result station done machine)

/-- After the gap, either 10 or 01 encodes the payload. -/
def send (w : List Instruction) (H n : Nat) (b : Bool) (suffix : Row) : Row := fun j =>
  if j<13+2*n then base w H j else if j=13+2*n then !b else
    if j=14+2*n then b else suffix (j-(15+2*n))

variable {x : Row} {n t H : Nat} {b : Bool} {u v w : List Instruction}

theorem send.ok (w : List Instruction) (H : Nat) (hn : 2≤n) (b : Bool) (suffix : Row) :
    Message (send w H n b suffix) n b ∧ Installed (send w H n b suffix) w H := by
  have f : send w H n b suffix (13+2*n)= !b := by simp [send]
  have g : send w H n b suffix (14+2*n)=b := by
    rw [send,if_neg (by omega),if_neg (by omega),if_pos rfl]
  refine ⟨⟨hn,?_,fun j lo hi => ?_,f,?_⟩,fun j lo hi => ?_⟩
  · rw [send,if_pos (by omega),base,if_pos rfl]
  · rw [send,if_pos hi,base.blank _ _ _ lo]
  · rw [f,g];cases b <;> rfl
  rw [send,if_pos (by omega),base.installed _ _ _ lo hi]

theorem send.same (w : List Instruction) (H n : Nat) (b : Bool) (suffix : Row)
    (j : Int) (lo : j<13+2*n) : send w H n b suffix j=base w H j := by
  rw [send,if_pos lo]

/-- The receiver never overwrites the incoming suffix in its original
right-moving coordinates. -/
theorem send.suffix (w : List Instruction) (H n : Nat) (b : Bool) (suffix : Row) (t : Nat) :
    Supplies (frame (send w H n b suffix) t) (15+2*n) (frame suffix t) 0 := by
  apply Supplies.after
  intro i lo
  rw [send,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

def active (w : List Instruction) (b : Bool) :=
  machine (fun _ => false) 0 0 false w (fun _ => b)

theorem active.at (w : List Instruction) (b : Bool) (j : Int) :
    active w b j=if j<15 then station 0 w j else b := by
  simp [active,machine,load,prepare,build,attach,address]

theorem Message.transfer (m : Message x n b) (h : Installed x w H) (a : Armed w H n)
    (t : Nat) (le : t≤H) : frame x (n+t) (15-2*t)=ray (active w b) t 15 := by
  rw [Ruler.add,frame,ray,show (15:Int)-2*t+↑t=15-↑t by omega]
  apply light_cone
  intro i lo hi
  rw [active.at]
  by_cases near : i<14
  · rw [if_pos (by omega)]
    exact m.ready h a i (by omega) near
  by_cases atGuard : i=14
  · rw [atGuard,if_pos (by decide),station,if_neg (by decide),m.arrival.1]
  rw [show i=15 by omega,if_neg (by decide),m.arrival.2]

/-- Every intermediate accumulator value can be read, including the
payload itself at the empty prefix. -/
theorem Message.program (m : Message x n b) (h : Installed x (u++v) H)
    (a : Armed (u++v) H n) (le : 16*u.length≤H) :
    frame x (n+16*u.length) (15-2*↑(16*u.length:Nat))=result u b := by
  rw [m.transfer h a _ le]
  have q := Gates.checkpoint (x:=fun _ => false) (data:=fun _ => b) (d:=0) (n:=0)
    (far:=false) (fun _ lo => False.elim (by omega)) (by simp [Admitted]) u v
  have r := q.data.value
  rw [Nat.zero_add] at r
  exact r

theorem Message.answer (m : Message x n b) (h : Installed x w H) (a : Armed w H n)
    (le : 16*w.length≤H) :
    frame x (n+16*w.length) (15-2*↑(16*w.length:Nat))=result w b := by
  have p := m.program (u:=w) (v:=[]) (by simpa using h) (by simpa using a) le
  exact p

/-- Extra receiver width provides any prescribed number of further
carrier readings, still with no bound on the arrival delay. -/
theorem Message.more (m : Message x n b) (h : Installed x w H) (a : Armed w H n)
    (k : Nat) (le : done 0 w+4*k≤H) :
    let t := done 0 w+4*k
    frame x (n+t) (15-2*t)=result w b := by
  dsimp only
  rw [m.transfer h a _ le]
  have q := Gates.output (x:=fun _ => false) (data:=fun _ => b) (d:=0) (n:=0)
    (far:=false) (fun _ lo => False.elim (by omega)) (by simp [Admitted]) w
  exact q.hold k

def spacing (H : Nat) (B : Int) := 2^(B-14+2*H).toNat

theorem restored {B : Int} (right : ∀ j>B, x j=false) (k : Nat)
    (j : Int) (lo : 15-2*H≤j) : frame x (spacing H B*k) j=x j := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    have p := Cascade.prefix_period x B right (B-14+2*H).toNat (spacing H B*k)
      (B-j) (by omega)
    rw [Nat.mul_succ,← ih,frame,frame]
    unfold Cascade.frame at p
    rw [show B+↑(spacing H B*k+2^(B-14+2*H).toNat)-(B-j)=
      j+↑(spacing H B*k+2^(B-14+2*H).toNat) by omega,
      show B+↑(spacing H B*k)-(B-j)=j+↑(spacing H B*k) by omega] at p
    exact p

/-- The same input and the same program run again on one orbit.
The readout may be taken after an arbitrary number of full returns. -/
theorem Message.repeat (m : Message x n b) (h : Installed x w H) (pos : 0<H)
    {B : Int} (right : ∀ j>B, x j=false) (k : Nat) :
    let y := frame x (spacing H B*k)
    Message y n b ∧ Installed y w H := by
  refine ⟨⟨m.delay,?_,fun j l r => ?_,?_,?_⟩,fun j l r => ?_⟩
  · rw [restored right _ _ (by omega),m.marker]
  · rw [restored right _ _ (by omega),m.gap j l r]
  · rw [restored right _ _ (by omega),m.bit]
  · rw [restored right _ _ (by omega),restored right _ _ (by omega),m.live]
  rw [restored right _ _ l,h j l r]

/-- A single finite receiver for all these delays, both payloads and
every suffix. The waiting marker drops for the first time at the
arrival, with no test deadline. Idle inputs leave it high forever. -/
theorem aligned_delays (w : List Instruction) (H : Nat) (pos : 0<H)
    (le : 16*w.length≤H) (k : Nat) (b : Bool) (suffix : Row) :
    let n := 2^(2*H)*(k+1)
    let z := send w H n b suffix
    (∀ t, t<n → frame z t 14=true) ∧ frame z n 14=false ∧ frame z n 15=b ∧
    frame z (n+16*w.length) (15-2*↑(16*w.length:Nat))=result w b := by
  have two : 2≤2^(2*H)*(k+1) := by
    have l := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤2*H by omega)
    exact Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨m,h⟩ := send.ok w H two b suffix
  exact ⟨m.before,m.arrival.1,m.arrival.2,m.answer h (base.clock w H (k+1)) le⟩

end Rule30.Transit.West.Wait
