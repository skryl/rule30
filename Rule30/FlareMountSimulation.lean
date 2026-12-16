import Rule30.FlareMountTrack

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

open Prefix (alarm)

variable {p q : Program}

def simulation (g : Sound p q) (c : Complete p q) : Simulation (@next p) halted alarm where
  Rel s x := ∃ w j, Track q w j s x
  finish := by
    rintro s x ⟨w,j,h⟩ b
    exact h.finish g c b
  advance := by
    rintro s x ⟨w,j,h⟩ b
    obtain ⟨d,l,_,a,v⟩ := h.advance g b
    exact ⟨_,Nat.mul_pos (Nat.two_pow_pos _) l,⟨w,j+1,a⟩,v⟩

def certificate (g : Sound p q) (c : Complete p q) : CTS.Certificate p where
  encoding := code p q
  detector := alarm
  sim := simulation g c
  init := by
    intro w
    have h := track q (p:=p) (w:=w) (j:=0) (fun _ l => False.elim (by omega))
    rw [origin] at h
    exact ⟨w,0,h⟩

def aligned (l : Aligned p) : CTS.Certificate p :=
  certificate (alignedSound l) (alignedComplete l)

theorem correct (l : Aligned p) (w : Word) :
    Halts next halted (initial p w) ↔ alarm.eventually ((code p p).row w) :=
  (aligned l).correct w

theorem during (g : Sound p q) {w : Word} {j : Nat} (h : visit p w j)
    {t : Nat} (b : t≤time p w j) :
    ¬Mill.double (Mill.trace ((code p q).row w) 2) t ∧
    ¬alarm.fires (run ((code p q).row w) t) := by
  rw [encoded]
  cases z : persistent q w
  · have := precedence g h z
    exact ⟨(station p z).pair.2 _ (by unfold Mill.event;omega),
      (lamp p z).2 _ (by unfold date Mill.event;omega)⟩
  exact ⟨(hush p z).1.absent t,fun f => (hush p z).2 ⟨_,(Prefix.fires _).mp f⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
