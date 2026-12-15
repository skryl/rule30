import Rule30.DoubleTapeTrit

/-! Exclude all spurious synchronized keys through the receiver,
the packet and the entire source prehistory. At each multiple of
101 before the transfer finishes, the station's −28 bit is high,
whereas the first synchronized key needs a low bit there. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
open Ruler Receiver.Wave.Dispatch Routing.Op
set_option Elab.async false

variable {x y : Row} {p q u : Bool} {a : PC} {t : Nat}

theorem Hit.plain (h : Hit x y p a q u) (i : Int) (lo : -406≤i) (hi : i< -16) :
    x i=stock 0 i := by
  have e := h.low i hi
  rwa [Three.shield,if_neg (by omega)] at e

theorem Hit.before (h : Hit (run x t) y p a q u) (pos : 0<t) (lt : t<30) :
    ¬Three.Drive x 0 := by
  intro d
  have e := Station.prefixGap (x:=x) (by omega : t≤151) (by
    intro j lo hi
    rw [←Nat.zero_add t,←phase,Nat.zero_add]
    apply light_cone
    intro k l r
    rw [d _ (by omega) (by omega),Three.card,if_pos (by omega)])
    (fun i lo hi => h.plain i (by omega) (by omega))
  omega

theorem Hit.gap (h : Hit x y p a q u) (le : t≤303) (d : Three.Drive (run x t) 0) :
    t%101=0 := by
  by_cases odd : t=192 ∨ t=193
  · have f : frame x t (-405)=stock t (-405) := by
      rw [←Nat.zero_add t,←phase,Nat.zero_add]
      exact light_cone (fun _ _ _ => h.plain _ (by omega) (by omega))
    rw [frame,d _ (by omega) (by omega),Three.card,if_pos (by omega)] at f
    rcases odd with rfl|rfl <;> exact False.elim (by revert f;decide)
  apply Three.Present.gap _ le d
  intro j lo hi
  by_cases early : t≤191
  · rw [←Nat.zero_add t,←phase,Nat.zero_add]
    exact light_cone (fun _ _ _ => h.plain _ (by omega) (by omega))
  have b := (parameters p a q).1
  have v (p : Bool) (a : PC) (q : Bool) :
      303<lag p a q+10*steps p a q ∧
      -399≤ -406+(place p a q:Int)-9*steps p a q+2 := by decide +revert +kernel
  obtain ⟨s,g⟩ := v p a q
  have r := (h.first.1.right (steps p a q)).2 (t-lag p a q) (by omega) j (by omega)
  rwa [←add,show lag p a q+(t-lag p a q)=t by omega,←Three.shield.high _ _ _ lo] at r

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem forced (p : Bool) (a : PC) (q u : Bool) (i : Fin 4) :
    (evolve (pins p a q u) (101*i.val)).testBit (378-101*i.val)=true := by
  decide +revert +kernel

theorem Hit.early (h : Hit x y p a q u) (le : t≤303) :
    ¬Three.Drive (run x t) 0 := by
  intro d
  have e := h.gap le d
  have bit : (evolve (pins p a q u) t).testBit (378-t)=true := by
    have r := forced p a q u ⟨t/101,by omega⟩
    dsimp only at r
    rwa [show 101*(t/101)=t by omega] at r
  have w := (Receiver.Wave.Dispatch.read h.placed t (378-t) (by omega)).trans bit
  rw [←Three.shield.high _ _ _ (by omega),frame,show (-406:Int)+↑(378-t:Nat)+↑t= -28 by
    omega,d _ (by decide) (by decide)] at w
  exact Bool.false_ne_true w

theorem Hit.quiet (h : Hit x y p a q u) (next : Three.Drive (run x 404) 0)
    (lt : t<404) : ¬Three.Drive (run x t) 0 := by
  by_cases early : t≤303
  · exact h.early early
  intro d
  rw [show 404=t+(404-t) by omega,run_add] at next
  have e := (d.early (t:=404-t) (by omega)).gap (by omega) next
  omega

theorem excluded : Direction.Cascade.Alarm.Window.Excludes 57370 := by decide +kernel

theorem key (h : Three.Drive x 0) : Fits x (-30) 16 57370 := by
  have e (i : Fin 16) : Three.card 0 (-30+i.val)=(57370:Nat).testBit i.val :=
    by decide +revert +kernel
  intro i hi
  exact (h _ (by omega) (by omega)).trans (e ⟨i,hi⟩)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Trit
