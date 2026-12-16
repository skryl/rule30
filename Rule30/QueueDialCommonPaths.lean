import Rule30.QueueDialCommonGuard

/-! The common marker qualifies exactly command 8 at all real
source launch times, including nonhalting paths of arbitrary
length. Other ordinary ticks are governed by the guard theorem. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Flare.Focus.Path (live)
open Ruler (frame)

def instant (v : Bits) (i : Nat) :=
  start v+112*Binary.elapsed Tri.machine (Tri.tape v) i

private theorem rank (k n : Nat) (h : (2^k*(2*n+5))%512=256) : k=8 := by
  by_cases l : k<8
  · have q : ∀i:Fin 8, (2^i.val*(2*n+5))%512≠256 := by
      intro i
      have u := i.isLt
      rcases show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨
        i.val=6 ∨ i.val=7 by omega with e|e|e|e|e|e|e|e <;> rw [e] <;> omega
    exact False.elim (q ⟨k,l⟩ h)
  by_cases g : k=8
  · exact g
  obtain ⟨j,rfl⟩ : ∃j,k=9+j := ⟨k-9,by omega⟩
  rw [Nat.pow_add,Nat.mul_assoc] at h
  omega

variable (v : Bits)

theorem raw :
    Tri.votes (line v) ((line v).row (Tri.duration v))=(v.c,!v.b,!v.a) := by
  have z := decoded v (launch v) rfl
  rw [read] at z
  have a := congrArg Bits.a z
  have b := congrArg Bits.b z
  have c := congrArg Bits.c z
  dsimp only at a b c
  rw [Tri.votes,located,located,located,taps.1,taps.2.1,taps.2.2,
    show start v+112*Tri.duration v=launch v by unfold start launch;omega,←a,←b,c,
    Bool.not_not,Bool.not_not]

theorem slot : instant v 8=launch v := by rw [instant,Tri.whenRead,launch,start,Nat.mul_add]

theorem atCommand (i : Nat) (h : live Tri.machine (Tri.tape v) i) :
    armed (frame core.x (instant v i))=true ↔ i=8 := by
  rw [schedule]
  constructor
  · rintro ⟨w,q⟩
    have y : Binary.age 0 (Tri.tape v)+Binary.elapsed Tri.machine (Tri.tape v) i=
        Binary.age i (Tri.state v i).tape := (Binary.reaches (c:=line v) rfl h).2.1
    have e := (initial v).2
    have f := (initial w).2
    have g := (Tri.timing w).2
    have a : Binary.age 8 (Tri.output w)%512=256 := by unfold Binary.age;omega
    have z : Binary.age i (Tri.state v i).tape%512=256 := by
      unfold launch span instant start at q
      omega
    exact rank i _ z
  rintro rfl
  exact ⟨v,by rw [slot]⟩

theorem markedCommand (i : Nat) (h : live Tri.machine (Tri.tape v) i) :
    mark (frame core.x (instant v i))=true ↔
    i=8 ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  rw [mark,Bool.and_eq_true,atCommand v i h]
  by_cases l : i=8
  · rw [l,slot,decoded v _ rfl,Tri.verdict]
  exact iff_of_false (fun q => l q.1) (fun q => l q.1)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
