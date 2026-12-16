import Rule30.QuickLibrarySteer

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! A second inbound register on the steering plate.
Slow sends 0x306 west by 9 in 38 ticks. Fast is the original
4-bit register, west by 19 in 65 ticks. The proof certificates
retain alternative words where a single prefix loses information. -/

def period (slow : Bool) : Nat := if slow then 38 else 65
def length (slow : Bool) : Nat := if slow then 11 else 4
def bits (slow : Bool) : Nat := if slow then 0x306 else 8
def distance (slow : Bool) : Nat := if slow then 9 else 19
def lower (slow : Bool) : Nat := if slow then 1 else 5
def count (slow : Bool) : Nat := if slow then 4 else 5
def start (s : Bool) (i : Nat) :=
  ((if s then [0,9,20,31,38] else [0,15,27,39,51,65])[i]?).getD 0

def data : Bool → Nat → Nat × List Nat
  | false,0 => (134,[0x20c2ce63b339da4ee725f91cfe07d38184])
  | false,1 => (113,[0x11ce0610b9859cc76673b49dce4bf])
  | false,2 => (98,[0x1ac16731d99ced277392fc8e7])
  | false,3 => (84,[0x6a773b49dce4bf239fc0f])
  | false,4 => (70,[0x270392fc8e7f03e9c0,0x370392fc8e7f03e9c0])
  | false,5 => (50,[0x20c2ce63b339d])
  | true,0 => (87,[0x30630b398ecce7693b9c97])
  | true,1 => (77,[0x5f9fc0fa703085cc2ce,0xdf9fc0fa703085cc2ce,
      0x15f9fc0fa703085cc2ce,0x1df9fc0fa703085cc2ce])
  | true,2 => (65,[0x6bff03e9c0c21730,0x7bff03e9c0c21730,0xbbff03e9c0c21730,
      0x16bff03e9c0c21730,0x1fbff03e9c0c21730])
  | true,3 => (51,[0x11b40fa703085,0x61b40fa703085])
  | true,4 => (40,[0x60c616731d])
  | _,_ => (0,[])

def seed (s : Bool) := (data s 0).2.headD 0
def finish (s : Bool) := (data s (count s)).2.headD 0

def check (s : Bool) (i : Nat) :=
  let a := data s i
  let b := data s (i+1)
  decide (start s i ≤ start s (i+1)) &&
    a.2.all (fun z => Cone.anyOf a.1 z (start s (i+1)-start s i) b.1 b.2)

set_option maxHeartbeats 18000000 in
theorem table : ∀s : Bool,∀i : Fin (count s),check s i.val=true := by
  decide +kernel

structure Send (x : Row) (j : Int) (s : Bool) : Prop where
  below : ∀i<j,x i=wall j i
  window : Has x j (length s) (bits s)

variable {x : Row} {j : Int} {s : Bool}

theorem Send.beginning (h : Send x j s) :
    Has x (j-↑(2*period s:Nat)) (data s 0).1 (seed s) := by
  intro i l
  have shape : ∀b : Bool, (data b 0).1=2*period b+length b ∧
      ∀k : Fin (data b 0).1,(seed b).testBit k.val=
        if k.val<2*period b then base (↑k.val-↑(2*period b:Nat))
        else (bits b).testBit (k.val-2*period b) := by decide +kernel
  rw [(shape s).2 ⟨i,l⟩]
  have := (shape s).1
  dsimp only
  split
  · rw [h.below _ (by omega),wall];congr 1;omega
  rw [h.window _ (by omega)];congr 1;omega

theorem Send.chain (h : Send x j s) (i : Nat) (l : i≤count s) :
    ∃z∈(data s i).2,Has (run x (start s i)) (j-↑(2*period s:Nat)+↑(start s i)) (data s i).1 z := by
  induction i with
  | zero =>
    rw [show start s 0=0 by cases s <;> rfl,run,Int.natCast_zero,Int.add_zero]
    exact ⟨seed s,by cases s <;> decide,h.beginning⟩
  | succ i ih =>
    obtain ⟨z,w,e⟩ := ih (by omega)
    have a := table s ⟨i,l⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
    have u := Cone.choices e (a.2 z w)
    rw [←run_add,show start s i+(start s (i+1)-start s i)=start s (i+1) by omega,
      show j-↑(2*period s:Nat)+↑(start s i)+↑(start s (i+1)-start s i:Nat)=
        j-↑(2*period s:Nat)+↑(start s (i+1)) by omega] at u
    exact u

end Rule30.Quick.Seven.Library.Steer.Duet
