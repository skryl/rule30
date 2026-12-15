import Rule30.CompassBellApertureSevenSoundPortSpool

/-! A lock is sharpened at phase one after nine ordinary ticks.
At that phase the sixth bit is low and the seventh bit high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Packet

def tone : Q → Nat
  | .a => 1
  | .b => 6
  | .c => 12
  | .d => 5

def Seal (x : Row) (b : Int) (q : Q) :=
  Locked x b (tone q) ∧ (q=.a → x (b+6)=false ∧ x (b+7)=true)

private def west : Stage := ⟨5,8,[1,5,9,13,17,21,29,33,37,41,45,49,53,61]⟩
private def east : Stage := ⟨5,6,[2,6,10,18,26,30,34,38,42,54,58,62]⟩

private def path : List Stage :=
  [⟨5,12,[3,5,13,21,27,31,35,37,45,47,51,53,59,61,63]⟩,
   ⟨5,7,[1,5,9,13,21,29,33,37,41,45,53,61]⟩,
   ⟨5,24,[3,5,13,21,31,35,37,45,47,51,53,61,63]⟩,
   ⟨5,13,[0,4,12,20,28,32,36,44,52,60]⟩,
   ⟨5,20,[0,6,14,22,32,38,46,48,54,62]⟩,
   ⟨5,22,[1,2,10,18,25,33,34,42,49,50,58]⟩,
   ⟨5,19,[2,6,10,14,26,30,34,38,42,46,50,54,58,62]⟩,
   ⟨5,28,[2,6,10,18,26,30,34,38,42,50,54,58]⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private theorem verified : Stride.Audit.chain 5 west path east=true := by decide +kernel

variable {x : Row} {b : Int} {t u : Nat}

theorem sharpen (h : Locked x b 5) : Seal (run x 9) b .a := by
  have s : west.holds x b := by
    have q : ∀z∈safe 5, z∈west.free.map west.val := by decide +kernel
    obtain ⟨_,z,e,f⟩ := h
    obtain ⟨a,g,w⟩ := List.mem_map.mp (q z e)
    exact ⟨a,g,by rw [w];exact f⟩
  obtain ⟨_,d⟩ := Stride.Audit.follows verified h.1 s
  have l : Has (run x 9) (b+1) 7 70 :=
    Stride.Audit.low d (by decide) (by decide +kernel)
  refine ⟨Stride.lockMore h 9 (by decide),fun _=>?_⟩
  rw [show b+6=b+1+↑(5:Nat) by omega,show b+7=b+1+↑(6:Nat) by omega,
    ←l 5 (by decide),←l 6 (by decide)]
  exact ⟨rfl,rfl⟩

theorem sealA (h : Locked x b t) (l : 9≤u) (e : (t+u)%13=1) :
    Seal (run x u) b .a := by
  have v := sharpen (Stride.lockMore (u:=5) h (u-9) (by omega))
  rwa [←run_add,show u-9+9=u by omega] at v

theorem sealNext {q : Q} (h : Locked x b t) (l : q≠.a) (e : (t+u)%13=tone q) :
    Seal (run x u) b q :=
  ⟨Stride.lockMore h u (by rw [←e,Nat.mod_mod]),fun v=>False.elim (l v)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
