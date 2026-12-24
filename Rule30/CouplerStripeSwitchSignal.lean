import Rule30.CouplerStripeSwitchWord

/-! An ordinary spatial word at a fixed location signals the
first occupied pair. No clock, countdown or comparison with a
reference row is part of this signal. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def Word (x : Row) (t : Nat) (j : Int) :=
  ∀i : Fin 9,Rule30.run x t (j-↑i.val)=datum i.val

def event (x : Row) (t : Nat) := Word x t (-1902)

def Signalled (x : Row) (t : Nat) (b : Bool) :=
  event x t ∧ (∀u,u<t → ¬event x u) ∧ Rule30.run x t (-1912)=(!b)

def launchAt (n : Nat) := 1902+980*n
def arrival (a : Lane) (n : Nat) := launchAt n+index (a n)

variable {x : Row} {t n : Nat} {a b : Lane}

theorem absent (j : Int) (t : Nat) :
    ¬∀i : Fin 9,bit (template (j-↑i.val)) t=datum i.val := by
  intro bad
  apply missing ⟨address j,by unfold address;omega⟩ ⟨t%7,by omega⟩
  intro i
  have e := bad i
  rw [template,show address (j-↑i.val)=(address j+i.val)%980 by unfold address;omega] at e
  simpa only [bit,Nat.mod_mod] using e

theorem everywhere (j : Int) (t : Nat) : ¬Word background t j := by
  intro h
  apply absent (j+↑t) t
  intro i
  rw [←evolves,ray,show j+↑t-↑i.val-↑t=j-↑i.val by omega]
  exact h i

theorem atSite (x : Row) (t n : Nat) (i : Int) :
    Rule30.run x t (-1902-i)=ray (focus x n) t (↑t-↑(launchAt n)-i) := by
  rw [translated,ray]
  congr 1
  unfold launchAt offset
  omega

theorem early (h : Empty a b n) (l : t<launchAt n) : ¬event (entries a b) t := by
  intro f
  apply absent (↑t-↑(launchAt n)) t
  intro i
  have y := f i
  rwa [atSite _ _ n,negative h.ready t _ (by omega)] at y

theorem showAt (h : Empty a b n) (o : Occupied a b n)
    (j i : Nat) (l : ↑j<limit (a n)) :
    Rule30.run (entries a b) (launchAt n+j) (-1902-↑i)=
      bit (view (a n) (↑j-↑i)) (1902+j) := by
  rw [atSite _ _ n,show (↑(launchAt n+j:Nat):Int)-↑(launchAt n)-↑i=↑j-↑i by omega,
    known h.ready o (by unfold launchAt;omega) _ (by omega),bit,bit,
    show (launchAt n+j)%7=(1902+j)%7 by unfold launchAt;omega]

theorem detect (h : Empty a b n) (o : Occupied a b n) :
    Signalled (entries a b) (arrival a n) (a n) := by
  have v := positions (a n)
  obtain ⟨g,r⟩ := matchAt (a n)
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [arrival,showAt h o _ i.val v]
    exact g i
  · intro u l
    by_cases f : u<launchAt n
    · exact early h f
    let j := u-launchAt n
    have y : j<index (a n) := by unfold j;unfold arrival at l;omega
    rw [show u=launchAt n+j by unfold j;omega]
    intro m
    apply beforeAt _ _ y
    intro i
    rw [←showAt h o j i.val (by omega)]
    exact m i
  rw [show (-1912:Int)= -1902-↑(10:Nat) by decide,arrival,showAt h o _ 10 v]
  exact r

theorem neighbor (h : Empty a b n) (o : Occupied a b n) :
    Rule30.run (entries a b) (arrival a n) (-1901)=(!a n) := by
  have p (q : Bool) : (↑(index q):Int)+1<limit q ∧
      bit (view q (↑(index q)+1)) (1902+index q)=(!q) := by
    cases q <;> decide +kernel
  obtain ⟨v,r⟩ := p (a n)
  rw [arrival,show (-1901:Int)= -1902-(-1) by decide,atSite _ _ n,
    show (↑(launchAt n+index (a n):Nat):Int)-↑(launchAt n)-(-1)=↑(index (a n))+1 by omega,
    known h.ready o (by unfold launchAt;omega) _ v,
    bit,show (launchAt n+index (a n))%7=(1902+index (a n))%7 by unfold launchAt;omega]
  exact r

theorem toggle (h : event x t) :
    Rule30.run x (t+1) (-1902)=(!Rule30.run x t (-1901)) := by
  have a := h ⟨1,by decide⟩
  have b := h ⟨0,by decide⟩
  change Rule30.run x t (-1902-↑(1:Nat))=datum 1 at a
  change Rule30.run x t (-1902-↑(0:Nat))=datum 0 at b
  rw [show (-1902:Int)-↑(1:Nat)= -1903 by decide,show datum 1=true by decide] at a
  rw [show (-1902:Int)-↑(0:Nat)= -1902 by decide,show datum 0=false by decide] at b
  rw [Rule30.run,Rule30.step,show (-1902:Int)-1= -1903 by decide,
    show (-1902:Int)+1= -1901 by decide,a,b]
  simp [localRule]

theorem writes (h : Empty a b n) (o : Occupied a b n) :
    Rule30.run (entries a b) (arrival a n+1) (-1902)=a n := by
  rw [toggle (detect h o).1,neighbor h o,Bool.not_not]

end Rule30.WriteChain.Switch
