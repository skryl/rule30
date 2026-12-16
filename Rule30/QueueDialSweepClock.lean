import Rule30.CopperGuardMeetRank
import Rule30.QueueDialSweepWave

/-! The physical clock supports all commands. Its real command tap is identified without being used by the installer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
open HiddenTile
set_option maxRecDepth 4096

set_option maxHeartbeats 45000

variable (w : Word) (b : Bool)

def boundary := station w.length-41*↑(contact w.length)

def clock : Clock where
  x := line w b
  d := Frontier.crown w.length
  P := 1
  E := Frontier.Uniform.epoch w.length
  B j := Copper.locate (line w b) (Frontier.crown w.length) (boundary w) (1*2^j)
  H i l := by
    rw [Ruler.same (header w b) _ _ l,header _ _ _ l]
    exact Frontier.moving w b 1 _ l
  L j := Copper.found (Copper.rewound (panel w b).1)
    (by have := Frontier.upper w b;unfold boundary station mouth Frontier.cut Copper.port Frontier.crown Frontier.edge;omega)
    (by rw [Nat.one_mul];exact Parity.dyadic j)

theorem table : Binary.Loaded (clock w b) Copper.Pad.program := by
  have a : (List.ofFn fun i : Fin (Fast.raw Copper.Pad.program).length =>
      (1:Nat).testBit i.val)=Fast.raw Copper.Pad.program := by decide +kernel
  apply Eq.trans _ a
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [clock]
  rw [header _ _ _ (by omega),Frontier.header]

theorem read (t : Nat) : (clock w b).row t=frame (line w b) t := by
  rw [Clock.row,show (clock w b).P=1 from rfl,Nat.one_mul];rfl

private theorem agree (c d : Clock) (a : c.P=1) (u : d.P=1) (k : Nat)
    (r : Int) (p : d.tap k=r) (x y : Row) (e : c.x=x) (f : d.x=y)
    (h : ∀i>r, x i=y i) : c.tap k=r := by
  have g := c.change k
  have z := d.change k
  rw [Clock.row,a,Nat.one_mul,e] at g
  rw [Clock.row,u,Nat.one_mul,f,p] at z
  exact g.unique (Copper.GuardMeet.transfer z h)

set_option maxHeartbeats 250000 in
theorem tap : (clock w b).tap (Frontier.rank w.length)=Frontier.pin w b :=
  agree (clock w b) (Frontier.Uniform.clock w b) rfl rfl (Frontier.rank w.length)
    (Frontier.pin w b) (by
      rw [Frontier.Uniform.sameTap,Frontier.tap _ _ _ _ (by omega)];rfl)
    (line w b) (Frontier.Uniform.line w b) rfl rfl
    (fun i h => preserved w b _ (by
      have := Frontier.near w b
      unfold Frontier.cut Frontier.flight;omega))

theorem commandAt (i : Nat) (h : Frontier.Valid w b i) :
    let c := clock w b
    let t := Frontier.Uniform.instant w b i
    let s := Frontier.current w b i
    Binary.State c s t ∧ (∀ j v,parse c 3 (c.row t) j v=true ↔ i=j ∧ v=s.tape) := by
  obtain ⟨a,e,l⟩ := Frontier.Uniform.priced w b i h
  have y : (Frontier.Uniform.clock w b).E=(clock w b).E := rfl
  have z : Binary.capacity (Frontier.Uniform.clock w b) 3 i=Binary.capacity (clock w b) 3 i := by
    rw [Binary.capacity,Binary.capacity,y]
  rw [y] at e
  rw [z] at l
  exact ⟨⟨i,a,e,by rw [show (Fast.raw Copper.Pad.program).length=3 by decide];exact l⟩,Binary.parsed _ e l⟩

theorem advance (i : Nat) (h : Frontier.Valid w b (i+1)) :
    let c := clock w b
    let t := Frontier.Uniform.instant w b i
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row t) d ↔ d=j) ∧
      t+j=Frontier.Uniform.instant w b (i+1) ∧ Binary.State c (CTS.next (Frontier.current w b i)) (t+j) := by
  have m := Frontier.lives w b _ h
  have v : Frontier.Valid w b i := by
    rcases h with q|q
    · exact Or.inl q
    exact Or.inr (by omega)
  obtain ⟨j,q,p,d,s⟩ := Frontier.Uniform.uniqueMove w b i h
  have s₀ : Binary.State (clock w b) (CTS.next (Frontier.current w b i)) (Frontier.Uniform.instant w b i+j) := by
    rw [d]
    have z := (commandAt w b (i+1) h).1
    rwa [Frontier.current,successor] at z
  refine ⟨j,q,?_,d,s₀⟩
  obtain ⟨_,f,g⟩ := Frontier.Uniform.priced w b i v
  have u : (Frontier.current w b i).tape≠[] := m i (by omega)
  obtain ⟨a,r,e⟩ := List.exists_cons_of_ne_nil u
  rw [e] at f g
  have a₂ := Binary.rawMove _ (Frontier.Uniform.table w b) f g
  have y : (Frontier.Uniform.clock w b).E=(clock w b).E := rfl
  rw [y] at f
  have z : Binary.capacity (Frontier.Uniform.clock w b) 3 i=Binary.capacity (clock w b) 3 i := by
    rw [Binary.capacity,Binary.capacity,y]
  rw [z] at g
  have a₁ := Binary.rawMove _ (table w b) f g
  exact fun x => (a₁ x).trans (((a₂ x).symm).trans (p x))

theorem genuine :
    let c := clock w b
    let u := Frontier.Uniform.instant w b (Frontier.command w.length)
    parse c 3 (c.row u) (Frontier.command w.length) (Parity.result (Parity.bit w b))=true ∧
    c.row u (c.tap (Frontier.rank w.length))=Parity.bit w b := by
  have l : Frontier.Valid w b (Frontier.command w.length) := Or.inr (by omega)
  have z := ((commandAt w b _ l).2 _ _).mpr ⟨rfl,rfl⟩
  rw [Frontier.completed] at z
  refine ⟨z,?_⟩
  have z := (Frontier.Uniform.generatedAt w b).2.2
  rw [Frontier.Uniform.row,Frontier.Uniform.sameTap,Frontier.tap _ _ _ _ (by omega)] at z
  rw [read,tap,Ruler.same (preserved w b) _ _ (by
    have := Frontier.near w b
    unfold Frontier.cut Frontier.flight;omega)]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
