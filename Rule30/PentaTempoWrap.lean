import Rule30.PentaTempoFrame

/-! Each wrapped pair recovers its original frames in one extra
sweep. Five otherwise unused zeros move to the front or the back.
The choice is encoded in the raw stream seven places from its end. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false

def wrap (b : Bool) (v : Tape) :=
  if b then threes 5++padded 0 0 v else padded 0 0 v++threes 5

theorem wrapRun (P : Tape) (b : Bool) (v : Tape) :
    send P 0 (wrap b v)=⟨0,v⟩ := by
  have h : send P 0 (threes 5)=⟨0,[]⟩ := null P 0 1
  rw [wrap]
  split
  · rw [send.append,h];exact sealRun _ _ _ _
  rw [send.append,sealRun]
  simp only [pre,h,List.append_nil]

theorem wrapWidth (b : Bool) (v : Tape) : (wrap b v).length=6*v.length+15 := by
  have h := sealWidth 0 0 v
  rw [show (0 : Digit).val=0 by rfl] at h
  rw [wrap]
  split <;> rw [List.length_append,threes,List.length_replicate] <;> omega

theorem wrapCost (P : Tape) (b : Bool) (v : Tape) : cost P (wrap b v)=10*v.length+15 := by
  have h := sealCost P 0 0 v
  rw [show (0 : Digit).val=0 by rfl] at h
  rw [wrap]
  split <;> rw [cost.add,thirds] <;> omega

def Suffix (u : Tape) (b : Bool) :=
  ∃a, u=a++(0::shift 3 0)++(if b then [] else List.replicate 5 3)

theorem Suffix.prepend {u : Tape} {b : Bool} (h : Suffix u b) (v : Tape) :
    Suffix (v++u) b := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨v++a,by simp only [List.append_assoc]⟩

theorem wrapEnd (b : Bool) (v : Tape) : Suffix (wrap b (v++[3])) b := by
  obtain ⟨w,t⟩ := sealEnd 0 v
  cases b
  · exact ⟨w,by rw [wrap,t];rfl⟩
  exact ⟨threes 5++w,by rw [wrap,t,List.append_assoc];simp⟩

variable {α : Type}
def tag (mark : α → Bool) (u : List α) := (u.getLast?.map mark).getD false
def room (S : List α) (b : Bool) := if b then 12*F S+15 else 2*F S
def turnBill (S : List α) := 20*F S+15

variable [DecidableEq α]

def code (S : List α) (c : Controller α) (mark : α → Bool) (b : Bool) (u : List α) :=
  let v := tape S c u
  if b then wrap (tag mark u) v else v

theorem codeWidth (S : List α) (c : Controller α) (mark : α → Bool) (b : Bool)
    (u : List α) (len : u.length=2) :
    (code S c mark b u).length=room S b := by
  dsimp only [code,room]
  split
  · rw [wrapWidth,tapeWidth,len];omega
  rw [tapeWidth,len,Nat.mul_comm]

theorem codeCost (P : Tape) (S : List α) (c : Controller α) (mark : α → Bool)
    (u : List α) (len : u.length=2) :
    cost P (code S c mark true u)=turnBill S := by
  simp only [code,↓reduceIte,wrapCost,tapeWidth,len,turnBill]
  omega

theorem codeRun (P : Tape) (S : List α) (c : Controller α) (mark : α → Bool)
    (u : List α) : send P 0 (code S c mark true u)=⟨0,tape S c u⟩ := wrapRun _ _ _

theorem codeEnd (S : List α) (c : Controller α) (mark : α → Bool)
    (u : List α) (len : u.length=2) :
    Suffix (code S c mark true u) (tag mark u) := by
  obtain ⟨v,e⟩ := tapeEnd S c u (by intro h;rw [h] at len;contradiction)
  dsimp only [code,↓reduceIte]
  rw [e]
  exact wrapEnd _ _

end Rule30.Penta.Tempo
