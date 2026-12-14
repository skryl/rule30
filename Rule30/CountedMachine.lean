import Rule30.CountedBalance

/-!
The common prefix includes the receiver and every packet in the
user's program. The length choice affects only the input material
to its right. The program acts on all three synchronized states.
-/
namespace Rule30.Counted
open Packet Packet.Machine TritLatch Watched.Control.Twelve
open Watched.Gates (Op result)

theorem shared_packet (n : Nat) (b : Bool) (u : Commands) (x k : Nat) :
    Has (launch n b u x).raw (trit.start (origin u.length-sync n) k)
      326 (trit.command (future u k)) := by
  have e := (launch n b u x).waiting.tape (k+(lead b).length)
  rw [common_head,show future (launch n b u x).cmd = stream (lead b) (future u) from
    stream_append _ _ _,stream_after,offset] at e
  rw [offset]
  rwa [show origin u.length-↑(sync n)+326*↑(lead b).length-
    326*(↑(k+(lead b).length)+1)=origin u.length-↑(sync n)-326*(↑k+1) by omega] at e

/-- The whole initial half-line to the left of the varying input is equal,
even if both the length selector and the entire payload change. -/
theorem common (n : Nat) (b c : Bool) (u : Commands) (x y : Nat) (i : Int)
    (hi : i<origin u.length-sync n) :
    actual (launch n b u x) i=actual (launch n c u y) i := by
  by_cases a : i ≤ -↑(sync n+216*u.length:Nat)
  · exact same_receiver _ _ _ _ _ _ _ rfl i a
  let j := origin u.length-sync n
  let k := (j-1-i).toNat/326
  let z := (i-trit.start j k).toNat
  have h (v : Bool) (p : Nat) :
      actual (launch n v u p) i=(trit.command (future u k)).testBit z := by
    have s : Same (actual (launch n v u p)) (launch n v u p).raw (sync n+216*u.length) := by
      rw [←length n v u p]
      exact packet_side (fun _ => launch n v u p) []
    rw [s i (by omega),shared_packet n v u p k z (by unfold z k j;rw [offset];omega)]
    congr 1
    unfold z k j
    rw [offset]
    omega
  exact (h b x).trans (h c y).symm

theorem inputs (n : Nat) (b : Bool) (u : Commands) (g : Op) (a c : Bool) (extra : Nat) :
    let p := launch n b u (Cargo.load g a c+2^49*extra)
    let i := operand p.head p.turns b
    actual p i=a ∧ actual p (i+1)=c := by
  let p := launch n b u (Cargo.load g a c+2^49*extra)
  have h : Same (actual p) p.raw p.duration := packet_side (fun _ => p) []
  have e := p.span
  have f : 1-↑p.duration≤operand p.head p.turns b := by unfold operand;omega
  change actual p (operand p.head p.turns b)=a ∧ actual p (operand p.head p.turns b+1)=c
  rw [h _ f,h _ (by omega)]
  exact p.waiting.inputs (Cargo.encode g a c extra)

def pad : Nat → Commands
  | 0 => []
  | m+1 => 0::0::pad m

theorem padding (m : Nat) : (pad m).length=2*m ∧ ∀ s, trit.execute s (pad m)=s := by
  induction m with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ m ih =>
    rw [show pad (m+1)=lead false++pad m by rfl]
    constructor
    · rw [List.length_append,ih.1,show (lead false).length=2 by rfl];omega
    · intro s
      rw [execute_append,identity,ih.2]

def finish (n : Nat) (u : Commands) : Commands :=
  u++pad ((784+60*n-110*u.length+219)/220)

theorem room (n : Nat) (u : Commands) :
    784+60*n≤110*(finish n u).length := by
  rw [finish,List.length_append,(padding _).1]
  omega

variable {α : Type} (δ : α → Fin 3 → Fin 3) (accept : Fin 3 → Bool)

def program (n : Nat) (v : List α) : Commands :=
  finish n (Trit.compile δ v++Trit.letter (fun s => stateBit (accept s)))

def report (n : Nat) (v : List α) : Nat := sync n+216*(program δ accept n v).length+21

def machine (n : Nat) (v : List α) (b : Bool) (g : Op) (a c : Bool) (extra : Nat := 0) :=
  launch n b (program δ accept n v) (Cargo.load g a c+2^49*extra)

/-- The alarm is tested on every row, with a single schedule for both
lengths, all truth tables, all four inputs and all right continuations. -/
theorem automatic (n : Nat) (v : List α) (b : Bool) (g : Op) (a c : Bool) (extra t : Nat) :
    let stop := report δ accept n v
    pulse.fires (run (actual (machine δ accept n v b g a c extra)) t) ↔
      stop≤t ∧ (t-stop)%17=0 ∧ accept (Trit.eval δ (decode b (result g a c)) v)=true := by
  apply synchronized n b (program δ accept n v) (room _ _) (Cargo.encode g a c extra)
  rw [program,finish,execute_append,(padding _).2,execute_append,Trit.execute_compile]
  exact (Trit.realize _).2 _

theorem accepts (n : Nat) (v : List α) (b : Bool) (g : Op) (a c : Bool) (extra : Nat) :
    pulse.eventually (actual (machine δ accept n v b g a c extra)) ↔
      accept (Trit.eval δ (decode b (result g a c)) v)=true := by
  constructor
  · rintro ⟨t,hit⟩
    exact ((automatic δ accept n v b g a c extra t).mp hit).2.2
  intro h
  exact ⟨report δ accept n v,(automatic _ _ _ _ _ _ _ _ _ _).mpr
    ⟨Nat.le_refl _,by rw [Nat.sub_self],h⟩⟩

end Rule30.Counted
