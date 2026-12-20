import Rule30.TrackSpoolHeraldWatch
import Rule30.DoubleRelayBobbinTrackTiming

/-! At each low turn the monitor resets and arms. At the high turn the
second X letter alone determines whether it reports. If that letter
is a one then no later letter of the turn can produce a false report. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 1900000

def cfg (P : Word) (p : Bool) (u : Word) :=
  Weave.start (Track.machine P).compile (p,u)
def cost (P : Word) (p : Bool) (u : Word) :=
  Weave.cost (Track.machine P).compile (p,u)
def clock (P : Word) (u : Word) (k : Nat) :=
  Weave.clock (Track.machine P).compile (false,u) k

theorem quiet (p : Bool) (u : Word) : X clear p u=clear := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [X,show tick clear ((Weave.slot p).val+b.toNat)=clear by
      cases p <;> cases b <;> decide +kernel,ih]

theorem locked (p : Bool) (u : Word) : X hit p u=hit := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [X,show tick hit ((Weave.slot p).val+b.toNat)=hit from rfl,ih]

theorem reset {s : Mode} (h : s≠hit) (a : Bool) (u : Word) :
    X s false (a::u)=clear := by
  rw [X,show tick s ((Weave.slot false).val+a.toNat)=clear by
      cases s <;> cases a <;> first | contradiction | rfl,quiet]

theorem choose (a b : Bool) (u : Word) :
    X armed true (a::b::u)=if b then clear else hit := by
  rw [X,show tick armed ((Weave.slot true).val+a.toNat)=first by cases a <;> rfl,X]
  cases b
  · exact locked _ _
  exact quiet _ _

theorem boundary (s : Mode) (P : Word) (p : Bool) (u : Word) :
    watch s (cfg P p u) (cost P p u)=scan (p:=Weave.program (Track.machine P).compile)
      (X s p u) (Weave.slot p) (Weave.middle (Weave.stream (Track.machine P).compile (p,u))) := by
  let c := (Track.machine P).compile
  have w : watch s (cfg P p u) (8*u.length)=X s p u := by
    have r := pass s (cfg P p u)
    rw [show (cfg P p u).tape.length=8*u.length from Weave.length _] at r
    exact r.trans (inputScan c s p u)
  change watch s (cfg P p u) (8*u.length+(Weave.middle (Weave.stream c (p,u))).length)=_
  rw [add,w,cfg,Weave.middleAt]
  exact pass _ _

theorem low {s : Mode} {u : Word} (P : Word) (h : s≠hit) (n : u≠[]) :
    watch s (cfg P false u) (cost P false u)=armed := by
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil n
  rw [boundary,reset h]
  exact arm (Track.machine P).compile clear false a
    (none::(v.flatMap ((Track.machine P).compile.write false)))

theorem high (P : Word) (ne : P≠[]) (a b : Bool) (v : Word) :
    watch armed (cfg P true (a::b::v)) (cost P true (a::b::v))=
      if b then armed else hit := by
  rw [boundary,choose]
  cases b
  · exact keep _ hit _ _ (Or.inl rfl)
  cases a
  · exact arm _ clear true false (none::((true::v).flatMap ((Track.machine P).compile.write true)))
  cases P with
  | nil => contradiction
  | cons b P =>
    exact arm _ clear true b
      (P.map some ++ [none] ++ [] ++ [] ++ (true::v).flatMap ((Track.machine (b::P)).compile.write true))

theorem firstLow {s : Mode} (P w : Word) (h t : Nat) (a : s≠hit)
    (l : w.length=2^h*(4*t+1)) :
    watch s (cfg P false w) (clock P w (h+1))=armed := by
  induction h generalizing w s with
  | zero =>
    have p : w≠[] := by rw [←List.length_pos_iff,l,Nat.pow_zero,Nat.one_mul];omega
    rw [clock,Weave.clock,Weave.clock,Nat.zero_add];exact low P a p
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^h),Nat.mul_assoc] at l
    have pos := Nat.mul_pos (Nat.two_pow_pos h) (show 0<4*t+1 by omega)
    have p : w≠[] := by rw [←List.length_pos_iff];omega
    have e : (Track.machine P).turn (false,w)=(false,thin w) := by
      rw [halve,decide_eq_false (by omega)]
    rw [clock,Timing.clock_succ,add]
    have u := low P a p
    have v := Weave.step (Track.machine P).compile (false,w)
    rw [Weave.Machine.exactly,e] at v
    rw [cfg] at u ⊢
    rw [cost] at u
    rw [u,v,e]
    exact ih _ (by decide) (by rw [thin_length,l];omega)

end Rule30.TrackSpool.Herald
