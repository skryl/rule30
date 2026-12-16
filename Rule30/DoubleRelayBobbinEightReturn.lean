import Rule30.DoubleRelayBobbinEightPin

/-! The growing table feeds an optional pair of records into a new
phase-zero write behind an arbitrarily long older output. The two
commands of the decision have separate roles. Changing the first bit
is sufficient to redirect all subsequent source commands. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line config tick table cursor takeOne)
set_option Elab.async false

def amount (m : Nat) (b : Bool) := 3*m+2*b.toNat
def bonus (b : Bool) := if b then input 2 else []
def trigger (m : Nat) (b d : Bool) :=
  state grow 6 (b::d::input (3*m))
def index (n k : Nat) := value grow n k/2
def readAt (n k : Nat) := pin grow n k+2+24*index n k

theorem positive (n k : Nat) (h : 0<n) : 0<value grow n k := by
  have := more n k h
  omega

theorem generated (n k : Nat) (h : 0<n) :
    config (program grow) (input n) (pin grow n k)=
      trigger (index n k) (decision grow n k) (!decision grow n k) := by
  have u := positive n k h
  have e := (switch grow n k u).1
  have l : older grow (value grow n k)=input (3*index n k) := by
    rw [older,index]
    split <;> rfl
  rw [l] at e
  have x : line (program grow) (input n) (pin grow n k)≠[] := by
    rw [←queue,e]
    simp
  have y := HiddenTile.Ivy.Fifo.phase x
  have z : cursor (program grow) (pin grow n k)=(6:Fin 8) := by
    apply Fin.ext
    exact (boundary _ _ _ u).2
  rw [z] at y
  change (config (program grow) (input n) (pin grow n k)).tape=_ at e
  generalize config (program grow) (input n) (pin grow n k)=c at y e ⊢
  rcases c with ⟨i,w⟩
  change i=_ at y
  change w=_ at e
  rw [y,e]
  rfl

theorem route (m : Nat) (b d : Bool) :
    iterateSource CTS.next (trigger m b d) 2=start grow (amount m b) := by
  have a : iterateSource CTS.next (trigger m b d) 2=
      state grow 0 (input (3*m)++bonus b) := by
    have e := Code.passBy (p:=program grow) (6:Fin 8) [b,d] (input (3*m))
    have u : Code.shift (p:=program grow) (6:Fin 8) [b,d].length=(0:Fin 8) := by
      apply Fin.ext;change (6+2)%8=0;decide
    have v : Code.emit (p:=program grow) (6:Fin 8) [b,d]=bonus b := by
      cases b <;> cases d <;> rfl
    rw [u,v] at e
    exact e
  rw [a,amount,start,input.append]
  cases b <;> rfl

theorem redirected (m t : Nat) (b d : Bool) :
    iterateSource CTS.next (trigger m b d) (2+t)=
      config (program grow) (input (amount m b)) t := by
  rw [Code.plus,route];rfl

theorem effect (m : Nat) :
    decision grow (amount m true) 0=decision grow (amount m false) 0 ∧
    decision grow (amount m true) 1≠decision grow (amount m false) 1 := by
  change decision grow (3*m+2^1) 0=decision grow (3*m) 0 ∧
    decision grow (3*m+2^1*1) 1≠decision grow (3*m) 1
  exact ⟨preserve _ _ _ (by decide),flip _ _ _ (by decide)⟩

theorem returnAt (m : Nat) (b d : Bool) :
    iterateSource CTS.next (trigger m b d) (2+24*m)=
      state grow 0 (bonus b++copies W (3*m)) := by
  rw [Code.plus,route,amount,start,input.append]
  have e := Code.passBy (p:=program grow) (0:Fin 8) (input (3*m)) (input (2*b.toNat))
  rw [input.length,show 8*(3*m)=24*m by omega] at e
  have g : Code.shift (p:=program grow) (0:Fin 8) (24*m)=(0:Fin 8) := by
    apply Fin.ext
    change (0+24*m)%8=0
    omega
  have v : Code.emit (p:=program grow) (0:Fin 8) (input (3*m))=copies W (3*m) :=
    congrArg CTS.Config.tape (first grow (3*m))
  rw [g,v] at e
  cases b <;> exact e

theorem returned (n k : Nat) (h : 0<n) :
    config (program grow) (input n) (readAt n k)=
      state grow 0 (bonus (decision grow n k)++copies W (3*index n k)) := by
  rw [readAt,Nat.add_assoc,config,Code.plus,←config,generated _ _ h,returnAt]

theorem repeated (n k : Nat) (h : 0<n) :
    ∃tail,queue grow n (readAt n k)=decision grow n k::tail ∧
      queue grow n (readAt n k+1)=tail++(if decision grow n k then W else []) := by
  have a : ∃tail,queue grow n (readAt n k)=decision grow n k::tail := by
    rw [queue,line,returned _ _ h]
    cases e : decision grow n k
    · have u := positive n k h
      have t : value grow n k%2≠1 := by simpa [decision] using e
      have v : 3*index n k=3*index n k-1+1 := by unfold index;omega
      rw [v,copies]
      exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨tail,a⟩ := a
  refine ⟨tail,a,?_⟩
  have f := (boundary grow n k (positive n k h)).2
  have g : cursor (program grow) (readAt n k)=(0:Fin 8) := by
    apply Fin.ext
    change readAt n k%8=0
    rw [readAt]
    omega
  rw [queue,tick,←queue,a,table,g]
  cases decision grow n k <;> simp [takeOne] <;> rfl

end Rule30.DoubleRelay.Bobbin.Eight
