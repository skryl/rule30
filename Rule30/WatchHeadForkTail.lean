import Rule30.WatchHeadForkProgram

/-! The reverse scan synchronizes in sixteen cells on every phase of
the final clock card. Consequently the distant initial tail is fixed
regardless of program size, selector, data or branch choices. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

open Quad.Glider.Courier (cancel)

def recover (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,b,c => (b,c)
  | k+1,b,c => recover a k (localRule (a.testBit k) b c) b

def natural (j : Int) (p : Nat) : Row := fun i =>
  if i<j then read blank p (j-1-i).toNat else driver j p i

variable {x y : Row} {j : Int} {p t : Nat} {s : Tape}

theorem backPair {n a : Nat} (h : Has (frame x 1) j n a) :
    (x j,x (j+1))=recover a n (x (j+↑n)) (x (j+↑n+1)) := by
  induction n with
  | zero => simp [recover]
  | succ n ih =>
    have e := h n (by omega)
    rw [Quad.Glider.Courier.tick] at e
    rw [recover,e,show j+↑(n+1:Nat)=j+↑n+1 by omega,
      show j+↑n+1+1=j+↑n+2 by omega,cancel]
    exact ih (fun i hi => h _ (by omega))

theorem sync (p : Nat) (b c : Bool) :
    recover (Card.pace.field p) 16 b c=recover (Card.pace.field p) 16 false false := by
  have e : ∀ i : Fin 15,∀ u v : Bool,
      recover (Card.pace.field i.val) 16 u v=
        recover (Card.pace.field i.val) 16 false false := by decide +kernel
  have k := e ⟨p%15,by omega⟩ b c
  dsimp only at k
  rwa [Card.samePhase _ (p:=p%15) (r:=p) (by omega)] at k

theorem deckRead (h : Deck x j p s) (n : Nat) :
    x (j-1-↑n)=read s p n := by
  induction n using Nat.strongRecOn generalizing j p s with
  | ind n ih =>
    rw [HeadChip.read.eq_def]
    split
    · rename_i l
      rw [h.top _ (by omega)]
      congr 1
      omega
    rename_i l
    rw [←ih _ (by have := (s 0).widths;omega) h.tail]
    congr 1
    omega

theorem deckEqual (h : Deck x j p s) (m : Deck y j p s) : Below x y j := by
  intro i l
  rw [show i=j-1-↑(j-1-i).toNat by omega,deckRead h,deckRead m]

theorem naturalDeck (j : Int) (p : Nat) : Deck (natural j p) j p blank := by
  apply read_deck
  intro i
  rw [natural,if_pos (by omega),show (j-1-(j-1-↑i)).toNat=i by omega]

theorem naturalRail (j : Int) (p : Nat) : Rail (natural j p) j p := by
  have w : ∀ i : Fin 15,(beat i.val || drive i.val)=drive i.val := by decide +kernel
  have e := w ⟨p%15,by omega⟩
  simp [beat,drive] at e
  simp [Rail,natural,driver,show ¬j+1<j by omega,show j+1≠j by omega,beat,drive]
  exact e

theorem previous (h : Deck (frame x 1) j p blank) :
    Deck x (j-233) (p+6) blank := by
  let y := natural j (p+14)
  have g : Deck y j (p+14) blank := naturalDeck _ _
  have a : Deck (frame y 1) j p blank :=
    (g.wait (naturalRail j (p+14))).phase (by omega)
  have b : Has (frame x 1) (j-233) 16 (Card.pace.field p) :=
    fun i l => h.top i (by change i<233;omega)
  have c : Has (frame y 1) (j-233) 16 (Card.pace.field p) :=
    fun i l => a.top i (by change i<233;omega)
  have w : (x (j-233),x (j-233+1))=(y (j-233),y (j-233+1)) := by
    rw [backPair b,backPair c,sync,sync p (y _)]
  have m := ((deckEqual h a).mono (k:=j-233) (by omega)).back
    (congrArg Prod.fst w) (congrArg Prod.snd w)
  have r : Deck y (j-233) (p+14+7) blank := g.tail
  exact (r.other m).phase (by omega)

theorem rewind (h : Deck (frame x t) j p blank) :
    Deck x (j-233*↑t) (p+6*t) blank := by
  induction t generalizing j p with
  | zero => simpa [origin] using h
  | succ t ih =>
    rw [add] at h
    rw [show j-233*↑(t+1:Nat)=j-233-233*↑t by omega,
      show p+6*(t+1)=p+6+6*t by omega]
    exact ih (previous h)

theorem skip (h : Deck x j p blank) (n : Nat) :
    Deck x (j-233*↑n) (p+7*n) blank := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show j-233*↑(n+1:Nat)=j-233*↑n-233 by omega,
      show p+7*(n+1)=p+7*n+7 by omega]
    exact ih.tail

end Rule30.HeadFork
