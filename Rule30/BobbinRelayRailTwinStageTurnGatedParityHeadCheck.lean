import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadWindow

/-!
Short edge codes and certificates excluding them.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def differs (w q : Nat) (p c : Bool) :=
  (List.range (span p)).any fun i => w.testBit (q-i) != (code p c).testBit i

def blank (p : Bool) (s : Strip) (q : Nat) :=
  solid p s q 14 && differs s.1 q false false && differs s.1 q false true &&
  differs s.1 q true false && differs s.1 q true true

def defined (p : Bool) (s : Strip) (q : Nat) (u v : Bool) :=
  solid p s q (span u) && !(differs s.1 q u v)

variable {x : Tape} {n q : Nat} {p c u : Bool} {s : Strip}
  {y : Row} {l : Int}

theorem excluded (h : Bound x n p s) (d : blank p s q=true) :
    clear x n p := by
  simp only [blank,Bool.and_eq_true] at d
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,f⟩,g⟩ := d
  rintro y l w ⟨z,m,t,k⟩
  obtain ⟨e,v⟩ := located h w a
  have j := fixed k.1 e
  subst z
  have r : differs s.1 q m t=true := by cases m <;> cases t <;> assumption
  obtain ⟨i,i',r'⟩ := List.any_eq_true.mp r
  have u := List.mem_range.mp i'
  have h' : span m≤14 := by cases m <;> decide
  exact (bne_iff_ne.mp r') ((v _ (by omega)).symm.trans (k.2 _ u))

theorem accepted (h : Bound x n p s) (f : Frame x n p y l) (d : defined p s q u c=true) :
    Packet y (l-↑q) u c := by
  rw [defined,Bool.and_eq_true] at d
  obtain ⟨e,v⟩ := located h f d.1
  refine ⟨e,?_⟩
  intro i r
  rw [v _ r]
  apply Decidable.byContradiction
  intro r'
  have b : differs s.1 q u c=true :=
    List.any_eq_true.mpr ⟨i,List.mem_range.mpr r,bne_iff_ne.mpr r'⟩
  have g := d.2
  rw [b] at g
  contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
