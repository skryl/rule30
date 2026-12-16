import Rule30.CopperGuardOctaveRemote
import Rule30.QuickJumpLayout
/-! Fixed periodic tails, literal operands and an arbitrary suffix.
Even in absolute coordinates the far western phase is independent
of the distance, program, raw operands and suffix. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false
open Quick (Agree Ready)
open Quick.Seven
open Quick.Seven.Jump (front time)
open Quick.Decade (packed rewind)
namespace Flight


def margin (n : Nat) := Quick.Decade.span (date n)
def origin (n : Nat) : Int := 1-↑(margin n)
def width (n : Nat) (w : List Bool) := margin n+time n+26+(w.drop 2).length
def body (n : Nat) (g : Fin 16) (w : List Bool) :=
  initial n g (w[0]?.getD false) (w[1]?.getD false) (Jump.saved (w.drop 2))
def code (n : Nat) (g : Fin 16) : Encoding where
  left := (Jump.code 0 0).left
  right := (Jump.code 0 0).right
  start _ := origin n
  data w := List.ofFn fun i : Fin (width n w) => body n g w (origin n+↑i.val)

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) (w : List Bool)

theorem raw (i : Int) :
    initial n g a b u i=if i=Jump.first n then a else if i=Jump.second n then b
      else initial n g false false u i := by
  by_cases h : i≤0
  · unfold initial packed
    rw [if_pos h,if_pos h,if_neg (by unfold Jump.first;omega),if_neg (by unfold Jump.second;omega)]
  have e := Jump.raw n g a b u i
  unfold initial
  unfold Jump.initial at e
  simp only [packed,if_neg h] at e ⊢
  exact e

theorem after (j : Nat) : initial n g a b u (↑(time n)+26+↑j)=u.testBit j := by
  have e := Jump.after n g a b u j
  rw [initial,show (↑(time n):Int)+26+↑j=1+↑(time n+25+j) by omega,Quick.Decade.east]
  rw [Jump.initial,show (↑(time n):Int)+26+↑j=1+↑(time n+25+j) by omega,Quick.Decade.east] at e
  exact e

theorem tail (j : Nat) :
    initial n g a b u (-↑(j+margin n))=Quick.Decade.ground 0 j := by
  have h : ∀i,socket (Jump.positive g) (i+155)=Quick.Decade.ground 0 i :=
    Quick.Decade.fixed (a:=0) (r:=Quick.Decade.ground 0) (fun _ => rfl)
      (cmd (Jump.positive g)) 0 10 (by decide)
  rw [initial,Quick.Decade.west,
    show j+margin n=j+Quick.Decade.span (time n)+155 by unfold margin date Quick.Decade.span;omega]
  exact Quick.Decade.fixed h _ _ _ (by unfold time;omega) _

theorem absolute (i : Nat) (l : margin n≤i) :
    initial n g a b u (-↑i)=Quick.Decade.ground 0 ((i+124)%155) := by
  have e := tail n g a b u (i-margin n)
  rw [Nat.sub_add_cancel l] at e
  rw [e,←Jump.ground_mod (i-margin n),
    show (i-margin n)%155=(i+124)%155 by unfold margin date time Quick.Decade.span at *;omega]

theorem encoding : (code n g).row w=body n g w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin n
  · rw [if_pos (show i<(code n g).start w from lo)]
    let j := (origin n-i-1).toNat
    have h : (code n g).left.read ((code n g).start w-i-1).toNat=Quick.Decade.ground 0 j := by
      simp only [code,Jump.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact Jump.ground_mod j
    rw [h,body,show i= -↑(j+margin n) by unfold j;unfold origin at *;omega,tail]
  rw [if_neg (show ¬i<(code n g).start w from lo)]
  have l : ((code n g).data w).length=width n w := List.length_ofFn
  have s : (code n g).start w=origin n := rfl
  dsimp only
  split
  · next h =>
      simp only [code,List.get_eq_getElem,List.getElem_ofFn]
      rw [show origin n+↑(i-origin n).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-↑(time n)-26).toNat
    have t : (w.drop 2).length+1≤j := by unfold j;unfold width origin at h;omega
    rw [body,show i=↑(time n)+26+↑j by unfold j;unfold width origin at h;omega,
      after,Jump.saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded : (code n g).row (a::b::w)=initial n g a b (Jump.saved w) := by
  rw [encoding];rfl

theorem detects :
    (∃t,Pair ((code n g).row (a::b::w)) 0 t) ↔ Quick.Program.value g a b=true := by
  rw [encoded,reports]

theorem firstTime (t : Nat) :
    FirstPair ((code n g).row (a::b::w)) 0 t ↔
      Quick.Program.value g a b=true ∧ t=4252+70*n := by
  rw [encoded,first,show date n=4252+70*n by unfold date time;omega]


end Flight

end Rule30.Copper.GuardOctave
