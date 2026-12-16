import Rule30.CompassQueueFlareDriftSwitch

/-! After a one-bit veto, the same complete decoder sees a productive tape forever. The two auxiliary pins exclude all readings beyond the permanent shield. -/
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

variable {x : Row} {m k j q t : Nat}

def Backstop (x : Row) (q : Nat) (z : Bool) := Cut.Locked (field x q) (if z then 3 else 2)

theorem obscured (h : Backstop x q z) :
    x 0=z ∧ regular x q=false ∧ ∀r≤q,even r=z → x (pin r)=true := by
  have a (y : Int) (l : y<6+286*↑q) :
      x y=bit (18+39*↑(if z then 3 else 2 : Nat)+(y-286*↑q-6)) := by
    have v := h.1 (y-286*↑q) (by omega)
    rw [field,slide,Int.sub_add_cancel] at v
    exact v
  have v : x 0=z := by
    rw [a _ (by omega)]
    cases z
    · rw [if_neg (by decide),same (j:=12+39*2) (by omega)];decide
    rw [if_pos rfl,same (j:=12+39*3) (by omega)];decide
  refine ⟨v,?_,?_⟩
  · have tab : ∀ w : Bool,∀ i : Fin 512,
        (Flare.shield (if w then 3 else 2)).testBit i.val=true →
        ((i.val.testBit 1 == !w) && !(i.val.testBit 5))=false := by decide +kernel
    have p := tab z ⟨word (field x q) 6 9,short ..⟩ h.2
    dsimp only at p
    rw [word_bit _ _ (show 1<9 by decide),word_bit _ _ (show 5<9 by decide),
      field,slide,slide] at p
    rw [regular,v]
    exact p
  intro r u e
  rw [pin,e,a _ (by split <;> omega)]
  cases z
  · rw [if_neg (by decide),if_neg (by decide),same (j:=15+39*2) (by omega)]
    decide
  rw [if_pos rfl,if_pos rfl,same (j:=14+39*3) (by omega)]
  decide

theorem blocked (h : Backstop x q z) (n : Nat) : locate x n=none := by
  apply clear
  intro r _
  obtain ⟨b,g,f⟩ := obscured h
  by_cases l : r≤q
  · rw [found,lit,b]
    by_cases p : even r=z
    · simp [p,f r l p]
    simp [Ne.symm p]
  have v : openTo x r=false := by
    cases u : openTo x r
    · rfl
    have k := (access r).mp u q (by omega)
    simp [g] at k
  simp [found,v]

theorem stopped (h : mark x q) (l : 7≤t) :
    Cut.Locked (field (run (flip x q) t) q) ((6+(t-7))%11) := by
  have a := (Cut.lock h).keep (by decide) (t-7)
  rw [←coordinates,←run_add,show Cut.delay false+(t-7)=t by
    rw [show Cut.delay false=7 by decide];omega,field,slideRun] at a
  exact a

theorem shield (h : mark x q) (t : Nat) :
    run (flip x q) t 2=clock (2+t) := by
  by_cases s : 7≤t
  · have v := (stopped h s).1 (2-286*↑q) (by omega)
    rw [field,slide,Int.sub_add_cancel] at v
    rw [v,clock];exact same (by omega)
  have v := Cut.baseRun (Cut.west (Cut.contact h) false) t (2-286*↑q)
    (by rw [show Cut.pin false=10 by decide];omega)
  rw [←coordinates,field,slideRun,slide,Int.sub_add_cancel] at v
  rw [v,clock,show Cut.lag false=2 by decide,show Cut.pin false=10 by decide]
  exact same (by omega)

theorem restored (h : mark x q) (l : j≤t) (m : Nat) :
    Backstop (run (flip x q) (tickAt m t-testAt j)) q (even (m+t)) := by
  have v := stopped h (t:=tickAt m t-testAt j) (by unfold tickAt testAt;split <;> omega)
  rw [show (6+(tickAt m t-testAt j-7))%11=(if even (m+t) then 3 else 2)
    by unfold tickAt testAt;split <;> omega] at v
  exact v

theorem reset (h : mark (run x (arrive j)) q) (l : j≤t) (m : Nat) :
    sample m x j q t=steady m t := by
  have v := restored h l m
  rw [sample,watch,if_neg (by unfold tickAt testAt;split <;> omega),view,blocked v]
  dsimp only
  rw [(obscured v).1,steady]
  have e : even (m+t)=even m ↔ t%2=0 := by
    simp only [even,decide_eq_decide]
    omega
  simp only [e]

theorem silent (h : j≤k) : Quiet (ring (yes k) j (k-j)) := by
  intro s
  rw [ring,watch]
  split
  · exact (signal k).1 _ (by unfold date testAt at *;omega)
  rw [shield (packet h)]
  unfold testAt clock
  exact same (by unfold testAt at *;omega)

theorem resume (h : j≤k) (l : j≤t) (m : Nat) :
    sample m (yes k) j (k-j) t=readAt m bare t := by
  rw [reset (packet h) l,negative]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
