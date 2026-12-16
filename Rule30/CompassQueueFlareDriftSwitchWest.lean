import Rule30.CompassQueueFlareDriftSwitchReturn

/-! For any positive delay the two autonomous orbits agree on the entire half-line through the chosen site until the exact write or reread tick. The changed data site is the very first disagreement at that location. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

variable {k j t m n d : Nat} {a : Int}

theorem wave_before (b : j≤k) (l : a≤line (k-j)) (f : t<572*j) :
    run (yes k) (33+t) a=run bare (33+t) a := by
  have v := travels k t
  by_cases g : a<center (site (22*k)) t
  · rw [v.1 a g,Mill.Socket.orbit]
    exact same (by unfold phase center site;omega)
  have u : a=center (site (22*k)) t ∧ a=line (k-j) ∧
      (t=572*j-2 ∨ t=572*j-1) := by
    unfold center site line at *
    omega
  have w := v.2
  rw [←u.1] at w
  have tab : ∀ i : Fin 32,∀ r : Fin 2,
      (flight (24+r.val)).testBit i.val=true → i.val.testBit 0=true := by decide +kernel
  have r := tab ⟨word (run (yes k) (33+t)) a 5,short ..⟩ ⟨t%26-24,by omega⟩
  dsimp only at r
  rw [show 24+(t%26-24)=t%26 by omega,word_bit _ _ (show 0<5 by decide),
    Int.natCast_zero,Int.add_zero] at r
  rw [r w,Mill.Socket.orbit]
  rcases u.2.2 with h|h
  · rw [same (j:=48+39*31) (by unfold line at *;omega)];decide
  rw [same (j:=48+39*32) (by unfold line at *;omega)];decide

theorem undisturbed (z : 0<j) (b : j≤k) (l : a≤line (k-j)) (u : t<testAt j) :
    run (yes k) t a=run bare t a := by
  by_cases h : t<33
  · have v := (Mill.Socket.ready k).opened.west false true false
    rw [yes,Cut.baseRun v _ _ (by unfold line at l;unfold Mill.base;omega),Mill.Socket.orbit]
    exact same (by unfold Mill.base;omega)
  by_cases d : t<arrive j
  · rw [show t=33+(t-33) by omega]
    exact wave_before b l (by unfold arrive at d;omega)
  let r := t-arrive j
  have g := Cut.baseRun (Cut.openWest (Cut.contact (packet b))) r
  have w := g (a-286*↑(k-j:Nat)) (by unfold r;unfold line at l;unfold testAt arrive at *;omega)
  rw [field,slideRun,←run_add,show arrive j+r=t by unfold r;omega,
    slide,Int.sub_add_cancel] at w
  rw [w,Mill.Socket.orbit]
  exact same (by unfold r;unfold arrive at *;omega)

theorem first (z : 0<j) (b : j≤k) :
    First (fun t => run (yes k) t (line (k-j))≠run bare t (line (k-j))) (testAt j) := by
  constructor
  · dsimp only
    rw [(comparison b).1,(comparison b).2];decide
  intro t l
  exact fun h => h (undisturbed z b (Int.le_refl _) l)

theorem trajectory (z : 0<n) (h : d≤2*m) :
    let q := station m d
    let j := start n d
    let x := row m n
    (∀t<testAt j,∀a≤line q,run x t a=run bare t a) ∧
    First (fun t => run x t (line q)≠run bare t (line q)) (testAt j) := by
  dsimp only
  have g : 0<start n d := by unfold start;omega
  have p : start n d≤launchIndex m n := by unfold start launchIndex last;omega
  rw [show station m d=launchIndex m n-start n d by unfold station launchIndex start;omega]
  exact ⟨fun _ u _ l => undisturbed g p l u,first g p⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
