import Rule30.DoubleRelayBobbinTrackTimingLast
import Rule30.DoubleRelayBobbinTrackTimingPattern

/-! Thirty commands before zero-tail exhaustion one high at phase
two writes the final X0. Its two possible predecessor sweeps have
mass two or three. They yield the same ten-bit tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096

def warning (P : Word) : CTS.Config (Weave.program (machine P).compile) :=
  ⟨⟨2,by change 2<8;decide⟩,ten⟩

theorem warn10 (P : Word) :
    iterateSource CTS.next (warning P) 10=Weave.start (machine P).compile (true,[false]) := by
  have e := Code.passBy (warning P).phase ten []
  rw [List.append_nil,show ten.length=10 from rfl] at e
  change iterateSource CTS.next (warning P) 10=_ at e
  rw [e]
  simp only [ten,List.replicate_succ,List.replicate_zero,Code.emit,Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil]
  have z : Code.shift (warning P).phase 10=Weave.slot true := by
    apply Fin.ext
    change (2+10)%8=4
    decide
  rw [z]
  rfl

private theorem two (P : Word) :
    iterateSource CTS.next (Weave.start (machine P).compile (false,[false])) 10=warning P := by
  have d := Weave.middleAt (machine P).compile (false,[false])
  rw [show 8*(false,[false]).2.length = 8 from rfl] at d
  rw [show (10:Nat)=8+2 from rfl,Code.plus,d]
  rfl

private theorem three (P : Word) :
    iterateSource CTS.next (Weave.start (machine P).compile (true,[false,false])) 30=warning P := by
  have d := Weave.middleAt (machine P).compile (true,[false,false])
  rw [show 8*(true,[false,false]).2.length = 16 from rfl] at d
  rw [show (30:Nat)=16+14 from rfl,Code.plus,d]
  let q := Weave.program (machine P).compile
  let xs := false::false::true::List.replicate 11 false
  have e := Code.passBy (p:=q) (Weave.slot true) xs ten
  rw [show xs.length=14 from rfl] at e
  change iterateSource CTS.next (⟨Weave.slot true,xs++ten⟩ : CTS.Config q) 14=_
  rw [e]
  simp only [xs,List.replicate_succ,List.replicate_zero,Code.emit,Bool.false_eq_true,↓reduceIte,List.nil_append,List.append_nil]
  have z : Code.shift (p:=q) (Weave.slot true) 14=(warning P).phase := by
    apply Fin.ext
    change (4+14)%8=2
    decide
  have k : Code.shift (p:=q) (Code.shift (Weave.slot true) 1) 1=
      (⟨6,by change 6<8;decide⟩ : Code.Position q) := by
    apply Fin.ext
    change ((4+1)%8+1)%8=6
    decide
  rw [z,k]
  rfl

theorem near (P : Word) (hP : 0<P.length) (p : Bool) (n : Nat) (hn : 2≤mass p n) :
    iterateSource CTS.next (Weave.start (machine P).compile (p,List.replicate n false))
      (20*mass p n-30)=warning P := by
  generalize d : mass p n=r at hn ⊢
  induction r using Nat.strongRecOn generalizing n p with
  | ind r ih =>
    by_cases a : r<4
    · cases p
      · obtain ⟨rfl,rfl⟩ : n=1 ∧ r=2 := by simp [mass] at d;omega
        exact two _
      obtain ⟨rfl,rfl⟩ : n=2 ∧ r=3 := by simp [mass] at d;omega
      exact three _
    obtain ⟨q,k,u,b,c⟩ := division P p n
    rw [d] at b c
    have v := zero_cost P p n hP
    rw [show 20*r-30=Weave.cost (machine P).compile (p,List.replicate n false)+
        (20*mass q k-30) by omega,Code.plus,Weave.step,Weave.Machine.exactly,u]
    apply ih (mass q k) (by omega) q k <;> first | rfl | omega

theorem last30 (P : Word) (hP : 0<P.length) (n : Nat) (hn : 0<n) :
    iterateSource CTS.next (Weave.start (machine P).compile (false,List.replicate n false))
      (40*n-30)=warning P := by
  rw [show 40*n=20*mass false n by simp [mass];omega]
  exact near P hP _ _ (by simp [mass];omega)

theorem warn30 (P : Word) (hP : 0<P.length) (t : Nat) :
    (iterateSource CTS.next (warning P) t).tape=[] ↔ 30≤t := by
  have a := phase_zero P hP 1 (10+t)
  rw [tape,Code.plus,show List.replicate 1 false=[false] from rfl,two] at a
  rw [a]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Timing
