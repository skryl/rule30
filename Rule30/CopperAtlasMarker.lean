import Rule30.CopperAtlasBirth

/-! No false 0110 in the dispatch or any later inner computation, even if the inner cyclic tag machine halts. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks mark markSize zeros)
open Duo (active negative)
set_option maxRecDepth 4096
open Flag (State scan scanned carries)
open Flag.State
theorem cleanInner {p : Program} (s : Config p) (i : Nat) (l : i≤24) :
    ¬carries (after (lift s) i).tape := by
  cases s with
  | mk j w =>
    cases w with
    | nil =>
      rw [Siren.freeze (show halted (lift (p:=p) ⟨j,[]⟩) from rfl)]
      exact Flag.clean (show scan init []≠bad by decide)
    | cons b w =>
      let s : Config p := ⟨j,b::w⟩
      let y : Word := if b then p.rules j else []
      refine Flag.noCopy (lift s) 24 ?_ (encode y) ?_ ?_ i l
      · change 24≤(encode (b::w)).length
        rw [size,List.length_cons];omega
      · change (after (lift s) 24).tape=(symbol b++encode w).drop 24++encode y
        rw [stepLift]
        have z : (CTS.next s).tape=w++y := by cases b <;> simp [s,CTS.next,y]
        change encode (CTS.next s).tape=_
        rw [z,append,show 24=(symbol b).length from rfl,List.drop_left]
      change scan init (encode (b::w)++encode y)≠bad
      rw [←append]
      exact (encodeClean _ _ (.inl rfl)).ne

variable (p : Program) (w : Word)

theorem blockClean (k j : Nat) (u : k≤j)
    (h : j-k=(current p w true true k).tape.length)
    (g : scan init ((current p w true true k).tape++(current p w true true j).tape)≠bad)
    (i : Nat) (l : k≤i) (z : i≤j) : ¬carries (current p w true true i).tape := by
  rw [show i=k+(i-k) by omega,transition]
  refine sweep h ?_ _ (by omega)
  rw [←transition,show k+(j-k)=j by omega]
  exact g

theorem never (i : Nat) : ¬carries (current p w true true i).tape := by
  by_cases e : i≤index p w
  · exact initialClean p w _ e
  by_cases r : i≤send p w+5
  · refine blockClean p w (index p w) (send p w+5)
      (by unfold send;omega) ?_ ?_ i (by omega) r
    · rw [generated]
      change _=(batch p w true true).length
      rw [batch,List.length_append,firstSize,
        show (framed true true).length=8 from rfl,send]
      omega
    rw [generated,released]
    change scan init (batch p w true true++(blocks (second p) w++zeros _))≠bad
    rw [scanned,scanned]
    exact (zerosClean _ _ (secondClean p w _ (batchClean p w))).ne
  by_cases d : i≤enter p w true true
  · refine blockClean p w (send p w+5) (enter p w true true)
      (by unfold enter finish;omega) ?_ ?_ i (by omega) d
    · rw [released]
      simp [cfg,zeros,secondSize,enter,finish,Nat.add_assoc];omega
    rw [released,entry]
    change scan init ((blocks (second p) w++zeros _)++encode w)≠bad
    rw [scanned,scanned]
    exact (encodeClean _ _ (zerosClean _ _ (secondClean p w _ (.inl rfl)))).ne
  let j := (i-enter p w true true)/24
  have v : inner p w j≤i ∧ i≤inner p w j+24 := by unfold inner j;omega
  rw [show i=inner p w j+(i-inner p w j) by omega,transition,execute]
  exact cleanInner _ _ (by omega)

theorem marker (a b : Bool) :
    (∃i, carries (current p w a b i).tape) ↔ active a b := by
  constructor
  · rintro ⟨i,h⟩
    by_cases e : active a b
    · exact e
    obtain ⟨rfl,rfl⟩ := negative e
    exact False.elim (never p w i h)
  exact fun h => ⟨_,(onset p w a b h).1⟩

end Rule30.Copper.Atlas
