import Rule30.CouplerEchoCode

/-! One ordinary installation for each input length of the Duo family.
The actual moving head drives a two-input gate. The computed wire
feeds a packet detectable from the origin alone. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)
open Duo (setup input scale epoch current strobe travel)
open Queue.Flare.Focus.Path (live)
open Queue.Binary (age State parse Move)
open Pulse (Word)

variable (n : Nat) (a b : Bool)

def sender := clock (setup n) a b (scale n).odd (age 0 (input n a b))

theorem loaded : Queue.Binary.Loaded (sender n a b) Pad.program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,
    show Queue.Fast.raw Pad.program=[true,false,false] by decide]
  change (List.ofFn fun i : Fin 3 => launch (setup n) a b (roof (setup n)+1+↑i.val))=
    [true,false,false]
  simp [List.ofFn_succ,crown,east (setup n) a b (roof (setup n)+1+1) (by omega),
    east (setup n) a b (roof (setup n)+1+2) (by omega)]

theorem advance (i : Nat) (l : live Pad.program (input n a b) (i+1)) :
    let c := sender n a b
    let t := strobe n a b i
    let s := current n a b i
    State c s t ∧ parse c 3 (c.row t) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Move c [2,1] (c.row t) d ↔ d=k) ∧
      t+k=strobe n a b (i+1) ∧ State c (CTS.next s) (t+k) := by
  have z := Queue.Binary.move (loaded n a b) rfl l
  rw [show (Queue.Fast.raw Pad.program).length=3 by decide,
    show Queue.Fast.shape Pad.program=[2,1] by decide] at z
  exact z

theorem address : (sender n a b).tap (Duo.count n+1)+↑(travel n)=31 := by
  have z : (sender n a b).tap (Duo.count n+1)=pin (setup n)+1 := by
    rw [sender,tap]
    exact congrArg (·+1) (rankAt (setup n) a b)
  rw [z,position,←Duo.date]
  omega

private theorem coordinates (q : Loop.Setup) {p : Nat} (g : p%2=1) (e t : Nat) (i : Int) :
    (clock q a b g e).row t i=run (start q a b) (1+p*t) (i+↑(p*t)) := by
  rw [run_add];rfl

theorem actual (i : Int) :
    (sender n a b).row (epoch n) i=
    run (encoding.row (input n a b)) (Loop.span (setup n)) (i+↑(travel n)) := by
  rw [installed,←Duo.date,sender,coordinates,Duo.travel]

theorem contact :
    let c := sender n a b
    let j := Duo.count n
    let t := epoch n
    let T := Loop.span (setup n)
    let x := encoding.row (input n a b)
    State c (current n a b j) t ∧ parse c 3 (c.row t) j (Duo.rest n a b)=true ∧
    c.tap (j+1)+↑(travel n)=31 ∧ c.row t (c.tap (j+1))=a ∧
    run x T 31=a ∧ run x T 29=(!b) ∧
    run x (T+2) 29=(!(a && b)) ∧ (Duo.Reads c (c.row t) ↔ run x (T+2) 29=true) := by
  have r := advance n a b (Duo.count n) (Duo.alive n a b)
  dsimp only at r ⊢
  rw [Duo.common _ _ _ _ (Nat.le_refl _)] at r
  have v : (current n a b (Duo.count n)).tape=Duo.rest n a b := by rw [Duo.generated];rfl
  refine ⟨r.1,by rw [←v];exact r.2.1,address n a b,?_,?_⟩
  · rw [actual,address,installed]
    exact (wire (setup n) a b).1
  rw [installed]
  have h := wire (setup n) a b
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  rw [h.2.2,Duo.epoch,←Duo.guardedRead r.1,Duo.marked]
  exact (show ∀ a b : Bool, (a && b)=false ↔ (!(a && b))=true by decide) a b

theorem noPrior (i : Nat) (l : i<Duo.count n) :
    ¬Duo.Reads (sender n a b) ((sender n a b).row (strobe n a b i)) := by
  have h := advance n a b i (fun j u => Duo.alive n a b j (by omega))
  exact fun g => (Duo.beforeMark n a b i l).2 ((Duo.guardedRead h.1).mpr g)

theorem firstDate (h : Duo.active a b) :
    let x := encoding.row (input n a b)
    let u := Loop.span (setup n)+108
    Onset (twice x) u ∧ Onset (literal x) u := by
  rw [installed]
  exact positive (setup n) a b h

theorem exactSignal :
    let w := input n a b
    let x := encoding.row w
    let g := Halts CTS.next Duo.guarded (Pad.first w)
    let e := Halts CTS.next CTS.halted (Pad.first w)
    ((∃t, twice x t) ↔ g) ∧ ((∃t, twice x t) ↔ e) ∧ ((∃t, literal x t) ↔ e) := by
  obtain ⟨h,f⟩ := Duo.outcome n a b
  dsimp only
  rw [installed,(response (setup n) a b).1,(response (setup n) a b).2]
  exact ⟨f.symm,h.symm,h.symm⟩

end Rule30.Coupler.Echo
