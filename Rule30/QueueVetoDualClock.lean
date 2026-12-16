import Rule30.QueueVetoDualRead

/-! The new row has its own Binary clock with unchanged initial
age and unit stride. It agrees through the real generated tap. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

variable (w : Word) (b : Bool)

def base (n : Nat) := hub n+shift n
def edgeAt (n : Nat) := base n-41*↑(date n)

theorem rawPanel : Coupler.Panel (run (line w b) (date w.length)) (base w.length) := by
  have h := (output w b).1
  constructor
  · intro i
    have q := h.1 i
    rwa [clean,boot,Copper.translate,show shift w.length+(hub w.length-↑i)=
      base w.length-↑i by unfold base;omega] at q
  intro i l
  have q := h.2 i l
  rwa [clean,boot,Copper.translate,show shift w.length+(hub w.length+1+↑i)=
    base w.length+1+↑i by unfold base;omega] at q

theorem upper (i : Int) (l : crown w.length≤i) : line w b i=train w b i := by
  have a := geometry w.length
  rw [line,Copper.upper _ _ _ _ _ (by unfold cut;omega),Uniform.upper _ _ _ l]

def clock : Clock where
  x := line w b
  d := crown w.length
  P := 1
  E := epoch w.length
  B k := Copper.locate (line w b) (crown w.length) (edgeAt w.length) (1*2^k)
  H i l := by
    rw [Ruler.same (upper w b) _ _ l,upper _ _ _ l]
    exact moving w b 1 _ l
  L k := Copper.found (Copper.rewound (rawPanel w b).1)
    (by have := geometry w.length;have := align w.length
        unfold point at this;unfold edgeAt base;unfold cut at this;omega)
    (by rw [Nat.one_mul];exact Parity.dyadic k)

theorem table : Queue.Binary.Loaded (clock w b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (1:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [clock]
  rw [upper _ _ _ (by omega),header]

theorem row (t : Nat) : (clock w b).row t=view w.length (clean w b) t := by
  rw [physical,Clock.row,show (clock w b).P=1 from rfl,Nat.one_mul]
  rfl

theorem tap : (clock w b).tap (rank w.length)=pin w b := by
  have q := (clock w b).change (rank w.length)
  have d := (Uniform.clock w b).change (rank w.length)
  rw [Uniform.sameTap,Frontier.tap _ _ _ _ (Nat.le_refl _),Uniform.row] at d
  have z : cut w.length≤pin w b := (fixed w b).below
  refine q.unique ⟨?_,?_⟩
  · rw [row,staged _ _ _ _ z,show (clock w b).x=line w b from rfl,
      line,Copper.upper _ _ _ _ _ z]
    exact d.1
  intro i l
  rw [row,staged _ _ _ _ (by omega),show (clock w b).x=line w b from rfl,
    line,Copper.upper _ _ _ _ _ (by omega)]
  exact d.2 _ l

theorem genuine :
    let n := w.length
    let c := clock w b
    let t := instant w b (command n)
    c.row t (c.tap (command n+1))=bit w b := by
  have q := (Uniform.generatedAt w b).2.2
  rw [Uniform.sameTap,Frontier.tap _ _ _ _ (Nat.le_refl _),Uniform.row] at q
  dsimp only
  rw [←rank,tap,row,staged _ _ _ _ (show cut w.length≤pin w b from (fixed w b).below)]
  exact q

end Rule30.QueueVeto.Frontier.Dual
