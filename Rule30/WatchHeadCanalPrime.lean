import Rule30.WatchHeadCanalChimeResult

/-! A regenerative packet carries a harmless but essential
preliminary delivery. One cycle before the first request, the
ordinary five-cell receiver field changes from 11110 to 11011.
It passes the gate, and the next field 00010 trips it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
open Packet
open Watched.Control.Seven.Edge.Sound (Port.permit)

abbrev Five := Bool × Bool × Bool × Bool × Bool

def packet (b : Int) (x : Row) : Five :=
  (x (b+4),x (b+5),x (b+6),x (b+7),x (b+8))
def idle : Five := (true,true,true,true,false)
def prime : Five := (true,true,false,true,true)
def request : Five := (false,false,false,true,false)
def accepts (w : Five) := Port.permit w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
def number (w : Five) :=
  w.1.toNat+2*w.2.1.toNat+4*w.2.2.1.toNat+8*w.2.2.2.1.toNat+16*w.2.2.2.2.toNat

variable {x : Row} {b : Int} {t : Nat}

private theorem snapshot {d : Stage} {ds : List Stage}
    (h : Lower x b t) (p : d.holds x b) (q : check t d ds=true)
    (i : Nat) (l : i≤ds.length) :
    ∃e,(d::ds)[i]?=some e ∧ e.holds (run x i) b := by
  induction i generalizing d ds x t with
  | zero => exact ⟨_,rfl,p⟩
  | succ i ih =>
    cases ds with
    | nil => simp at l
    | cons e es =>
      rw [check,Bool.and_eq_true] at q
      obtain ⟨_,u,f⟩ := Stage.advance h p q.1
      rw [List.length_cons] at l
      obtain ⟨a,z,v⟩ := ih u f q.2 (by omega)
      rw [show i+1=1+i by omega,run_add]
      exact ⟨_,by rw [Nat.add_comm];exact z,v⟩

private theorem low {d : Stage} (h : d.holds x b) (m : Nat) (l : m≤d.fixed) :
    Has x (b+1) m (d.bits%2^m) := by
  obtain ⟨v,_,u⟩ := h
  have z : d.val v%2^m=d.bits%2^m := by
    rw [Stage.val,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  intro i hi
  rw [←z,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact u _ (by unfold Stage.width;omega)

theorem sample {w i m : Nat} (p : Pulse x b) (a : i≤129)
    (q : ((start::crossing)[i]?).any (fun e => decide (m≤e.fixed) && e.bits%2^m==w)=true) :
    Has (run x i) (b-41+1) m w := by
  obtain ⟨e,h,g⟩ := snapshot p.1.west p.ready crossed i (by rw [width];exact a)
  rw [h] at q
  change (decide (m≤e.fixed) && e.bits%2^m==w)=true at q
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at q
  rw [←q.2]
  exact low g _ q.1

def read (w : Nat) : Five := (w.testBit 3,w.testBit 4,w.testBit 5,w.testBit 6,w.testBit 7)
def contact (x : Row) (b : Int) := Lower x b 4 ∧ Has x (b+1) 16 0x30db

theorem readAt {m w : Nat} (p : Has x (b+1) m w) (h : 8≤m) :
    packet b x=read w := by
  rw [packet,read,show b+4=b+1+↑(3:Nat) by omega,p 3 (by omega),
    show b+5=b+1+↑(4:Nat) by omega,p 4 (by omega),
    show b+6=b+1+↑(5:Nat) by omega,p 5 (by omega),
    show b+7=b+1+↑(6:Nat) by omega,p 6 (by omega),
    show b+8=b+1+↑(7:Nat) by omega,p 7 (by omega)]

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem traffic (p : Pulse x b) :
    packet (b-41) (run x 96)=idle ∧
    contact (run x 109) (b-41) ∧
    packet (b-41) (run x 109)=prime ∧
    packet (b-41) (run x 122)=request ∧
    accepts idle=true ∧ accepts prime=true ∧ accepts request=false := by
  have a := sample (m:=8) (w:=0x7b) (i:=96) p (by decide) (by decide +kernel)
  have c := sample (m:=16) (w:=0x30db) (i:=109) p (by decide) (by decide +kernel)
  have d := sample (m:=8) (w:=0x43) (i:=122) p (by decide) (by decide +kernel)
  exact ⟨readAt a (by decide),⟨(p.transfer.1.1 109 (by decide)).1.phase (by decide),c⟩,
    readAt c (by decide),readAt d (by decide),rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
