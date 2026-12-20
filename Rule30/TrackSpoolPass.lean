import Rule30.TrackSpoolRead

/-! Compare complete tapes and cursors with the actual eight-rule
cyclic tag pass. The intervention theorem goes beyond the three
original second appendants. Independently masking any subset of
the final three highs still gives the exact next cyclic-tag tape. -/
namespace Rule30.TrackSpool.Window
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Frame
set_option Elab.async false
set_option maxRecDepth 4000

def singleton := Weave.start table (true,[false])
def stage (n : Nat) (u : Frame) := if extra u then Choice.input n (high u) else singleton
def valid (n : Nat) (u : Frame) := extra u=true ∨ n=0

theorem content (n : Nat) : Weave.input (letters n)=many (block false) n := by
  have h := tape n false
  exact congrArg CTS.Config.tape h

theorem heading (n : Nat) (b : Bool) :
    formX n (!b,b,true,true,true,true)=Choice.input n b := by
  have h : Choice.input n b=
      (⟨Weave.slot true,Weave.input (Choice.opening b)++many (block false) n⟩ : Config) := by
    rw [←content]
    change (⟨Weave.slot true,Weave.input (Choice.opening b++letters n)⟩ : Config)=_
    rw [Weave.input,List.flatMap_append];rfl
  rw [h]
  cases n <;> cases b <;> rfl

theorem started (z : Int) (u : Frame) (n : Nat) (ok : valid n u) :
    readX (before z u) (origin z u) n=stage n u := by
  rw [firstRead]
  cases u
  · exact heading n true
  · exact heading n false
  all_goals
    simp only [valid,extra,Bool.false_eq_true,false_or] at ok
    subst n
    rfl

theorem halfway (z : Int) (u : Frame) (n : Nat) (ok : valid n u) :
    readY (generated z u) (origin z u+367) n=Code.pass (stage n u) := by
  rw [generatedRead]
  rcases ok with p|rfl
  · rw [stage,if_pos p,Choice.middle,p]
    cases high u <;> rfl
  cases u <;> rfl

theorem suffixPass (n : Nat) :
    Code.pass (⟨Weave.slot true,many (block true) n⟩ : Config)=
      (⟨Weave.slot true,many (block false) (n*2)⟩ : Config) := by
  have h : Code.pass (prepared n)=
      (⟨Weave.slot true,many (block true) n⟩ : Config) := tape n true
  rw [←h,returned]
  exact tape _ false

theorem follow (s t : Config) (e : Code.pass s=t) (p : t.phase=Weave.slot true) (n : Nat) :
    Code.pass (append s (many (block true) n))=append t (many (block false) (n*2)) := by
  have h := suffixPass n
  rw [←e] at p
  change Code.shift s.phase s.tape.length=Weave.slot true at p
  have g := congrArg CTS.Config.phase h
  have f := congrArg CTS.Config.tape h
  simp only [Code.pass,Code.rear] at g f
  rw [←e]
  simp only [append,Code.pass,Code.rear,List.length_append,←Code.add,Eight.emit.append,p,g,f]

theorem maskHead (a b c : Bool) :
    Code.pass (yHead blank true (true,a,b,c,true))=
      xHead blank 1 (false,a,b,c,true,true) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mask (n : Nat) (a b c : Bool) :
    Code.pass (formY n (true,a,b,c,true))=
      formX (n*2+1) (false,a,b,c,true,true) := by
  rw [formY,formX,follow _ _ (maskHead a b c) rfl, Nat.add_sub_cancel]
  rfl

theorem switched (z : Int) (u : Frame) (n : Nat) (a b c : Bool) :
    readX (replay z u a b c true) (origin z u+250) (n*2+1)=
      Code.pass (readY (changed z u a b c true) (origin z u+367) n) := by
  rw [changedRead,replayRead,mask]

theorem vacantPass (z : Int) (u : Frame) :
    readX (replay z u false false false false) (origin z u+250) 1=
      Code.pass (readY (changed z u false false false false) (origin z u+367) 0) := by
  rw [changedRead,replayRead];rfl

theorem finished (z : Int) (u : Frame) (n : Nat) (ok : valid n u) :
    readX (result z u) (origin z u+250) (n*2+1)=
      Code.pass (readY (generated z u) (origin z u+367) n) := by
  rw [lastRead,generatedRead]
  rcases ok with p|rfl
  · rw [p,mask]
  cases u <;> rfl

theorem passes (z : Int) (u : Frame) (n : Nat) (ok : valid n u) :
    readX (before z u) (origin z u) n=stage n u ∧
    readY (generated z u) (origin z u+367) n=Code.pass (stage n u) ∧
    readX (result z u) (origin z u+250) (n*2+1)=Code.pass (Code.pass (stage n u)) :=
  ⟨started z u n ok,halfway z u n ok,by rw [finished _ _ _ ok,halfway _ _ _ ok]⟩

end Rule30.TrackSpool.Window
