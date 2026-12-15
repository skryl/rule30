import Rule30.QueueDialRelay

/-! The western observer reads just three successive lows at its
fixed station. All stations from -164 westward are already quiet
during the seventeen ticks before the generated contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial
open Tower.Sentry.Canal
open Packet

def station (n : Nat) : Int := -164-41*↑n
def due (n : Nat) := 539+129*n

private theorem compact (more : Bool) :
    start true more=lay (-164) 5 (pack true more >>> 328) := by
  funext i
  by_cases h : i≤ -492
  · have w : Lower (lay (-164) 5 (pack true more >>> 328)) (-492) 0 :=
      (lower _ _ _).west.west.west.west.west.west.west.west.phase (by decide)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -492-↑j := ⟨(-492-i).toNat,by omega⟩
    rw [start,lower,w]
  by_cases l : i ≤ -164
  · have k : ∀ j : Fin 328,
        (pack true more).testBit j.val=Tower.Sentry.Canal.ground 5 (327-j.val) := by
      cases more <;> decide +kernel
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -492+1+↑j := ⟨(i+491).toNat,by omega⟩
    rw [start,Tower.Sentry.Canal.upper,lay,if_pos l,
      show (-164-(-492+1+↑j:Int)).toNat=327-j by omega]
    exact k ⟨j,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -164+1+↑j := ⟨(i+163).toNat,by omega⟩
  rw [start,Tower.Sentry.Canal.upper,Nat.testBit_shiftRight,
    show (-164:Int)+1+↑j= -492+1+↑(328+j:Nat) by omega,Tower.Sentry.Canal.upper]

theorem settled (more : Bool) : trace (start true more) (-164) 5 17 := by
  rw [compact]
  have h : inspect (fun _ _ => true) 17 5 (pack true more >>> 328)=true := by
    cases more <;> decide +kernel
  exact (inspected h _).1

private theorem phaseAt (more : Bool) (n : Nat) :
    Lower (start true more) (station n) (5+n) := by
  induction n with
  | zero => rw [compact];exact lower _ _ _
  | succ n ih =>
    rw [show station (n+1)=station n-41 by unfold station;omega]
    exact ih.west

theorem hotRow : Relay.High (run (start true false) 17) 0 := by
  refine ⟨fun i hi => ?_,?_,fun i hi => ?_⟩
  · rw [veto,dock,lower,decide_eq_false (by omega),Bool.xor_false]
  · rw [veto,dock]
    rfl
  rw [veto,dock,Tower.Sentry.Canal.upper,decide_eq_false (by omega),Bool.xor_false]

theorem coolRow : Relay.Low (run (start true true) 17) 0 := by
  rw [dock]
  exact ⟨fun i _ => lower _ _ _ i,rfl,fun i _ => (Tower.Sentry.Canal.upper _ _ _ i).symm⟩

theorem packetAt (n : Nat) :
    First (start true false) (station n) (due n) ∧
    Tower.Sentry.Canal.Pulse (run (start true false) (due n)) (station n) := by
  have h := Relay.high hotRow (3+n)
  rw [show (0:Int)-41-41*↑(3+n:Nat)=station n by unfold station;omega] at h
  rw [show due n=17+(135+129*(3+n)) by unfold due;omega]
  refine ⟨⟨by rw [run_add];exact h.1.1,?_⟩,by rw [run_add];exact h.2⟩
  intro t l
  by_cases g : t<17
  · exact (settled false).dark n t g
  rw [show t=17+(t-17) by omega,run_add]
  exact h.1.2 _ (by omega)

theorem noPacket (n t : Nat) : ¬hit (run (start true true) t) (station n) := by
  by_cases l : t<17
  · exact (settled true).dark n t l
  rw [show t=17+(t-17) by omega,run_add,
    show station n=0-41*↑(4+n:Nat) by unfold station;omega]
  exact Relay.low coolRow _ _

def listen (x : Row) (n t : Nat) := run x t (station n)
def triple (f : Nat → Bool) (t : Nat) :=
  ∃ s,t=s+2 ∧ f s=false ∧ f (s+1)=false ∧ f (s+2)=false

private theorem follows (more : Bool) (n t : Nat)
    (q : ∀ i<t,¬hit (run (start true more) i) (station n)) :
    Lower (run (start true more) t) (station n) (5+n+t) := by
  induction t with
  | zero => exact phaseAt _ _
  | succ t ih =>
    exact (ih (fun i h => q i (by omega))).next (q _ (by omega))

private theorem earlyLow (more : Bool) (n t : Nat)
    (q : ∀ i<t,¬hit (run (start true more) i) (station n)) :
    ¬triple (listen (start true more) n) t := by
  rintro ⟨s,rfl,a,b,c⟩
  have e (i : Nat) (l : i≤s+2) :
      listen (start true more) n i=Tower.Sentry.Canal.clock (5+n+i) :=
    (follows more n i (fun j h => q j (by omega))).current
  rw [e _ (by omega)] at a b c
  have z : ∀ i : Fin 13, Tower.Sentry.Canal.clock i.val=false →
      Tower.Sentry.Canal.clock (i.val+1)=false →
      Tower.Sentry.Canal.clock (i.val+2)≠false := by decide +kernel
  have d := z ⟨(5+n+s)%13,by omega⟩
  simp only [Tower.Sentry.Canal.clock,Nat.mod_mod,
    show ((5+n+s)%13+1)%13=(5+n+(s+1))%13 by omega,
    show ((5+n+s)%13+2)%13=(5+n+(s+2))%13 by omega] at d
  exact d a b c

theorem remoteQuiet (n t : Nat) : ¬triple (listen (start true true) n) t :=
  earlyLow true n t fun i _ => noPacket n i

theorem remoteFire (n : Nat) :
    triple (listen (start true false) n) (due n+1) ∧
      ∀ t<due n+1, ¬triple (listen (start true false) n) t := by
  obtain ⟨⟨⟨a,b⟩,q⟩,p⟩ := packetAt n
  refine ⟨?_,fun t l => earlyLow _ _ _ fun i h => q i (by omega)⟩
  have e : due n-1+1=due n := by unfold due;omega
  refine ⟨due n-1,by omega,?_,by rw [e];exact a,?_⟩
  · have g := (follows false n (due n-1) (fun i h => q i (by omega))).current
    rw [listen,g,Tower.Sentry.Canal.clock,show (5+n+(due n-1))%13=10 by unfold due;omega]
    rfl
  rw [listen,show due n-1+2=due n+1 by omega,run,Rule30.step,
    show station n-1=station n-↑(1:Nat) by omega,p.1,a,b]
  rfl

theorem remoteVeto (n t : Nat) :
    ¬triple (fun i => if i<17 then listen (start true false) n i else
      listen (cleared (run (start true false) 17)) n (i-17)) t := by
  have e : (fun i => if i<17 then listen (start true false) n i else
      listen (cleared (run (start true false) 17)) n (i-17))=listen (start true true) n := by
    funext i
    by_cases h : i<17
    · rw [if_pos h,listen,listen,
        (follows false n i (fun j l => (settled false).dark n _ (by omega))).current,
        (follows true n i (fun j _ => noPacket n j)).current]
    rw [if_neg h,clearedRow,listen,listen,←run_add,show 17+(i-17)=i by omega]
  rw [e]
  exact remoteQuiet n t

theorem remoteExact (more : Bool) (n : Nat) :
    (∃ t,triple (listen (start true more) n) t) ↔ Halts CTS.next CTS.halted (initial more) := by
  cases more
  · exact iff_of_true ⟨_,(remoteFire n).1⟩ ⟨3,generated.2.2.2.2⟩
  exact iff_of_false (fun ⟨t,h⟩ => remoteQuiet n t h) (fun ⟨i,h⟩ => (continuing i).1 h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial
