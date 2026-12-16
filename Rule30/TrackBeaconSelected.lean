import Rule30.TrackBeaconReread

/-! Addresses for every selected bit are fixed by its ordinal.
Both phases and head values refer to the literal source run. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin
open Residue.Deck (lead reverse)
set_option Elab.async false

def place (K j : Nat) := j/2*K+if j%2=0 then 57 else 80
def index (j : Nat) := lead.length+place width j

theorem selectAt (K : Nat) (a : 80<K) (n : Nat) (w : Word) (l : n*K≤w.length)
    (j : Nat) (g : j<2*n) :
    (takePairs K n w)[j]?=w[place K j]? := by
  induction n generalizing j w with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at l
    rw [takePairs]
    match j with
    | 0 =>
      rw [show place K 0=57 by simp [place]]
      change some (w[57]?.getD false)=w[57]?
      rw [List.getElem?_eq_getElem (by omega)];rfl
    | 1 =>
      rw [show place K 1=80 by simp [place]]
      change some (w[80]?.getD false)=w[80]?
      rw [List.getElem?_eq_getElem (by omega)];rfl
    | j+2 =>
      have z : place K (j+2)=K+place K j := by
        rw [place,place,show (j+2)/2=j/2+1 by omega,Nat.succ_mul,Nat.add_mod_right]
        omega
      change (takePairs K n (w.drop K))[j]?=_
      rw [ih _ (by rw [List.length_drop];omega) _ (by omega),List.getElem?_drop,z]

theorem dimensions : 80<width ∧ width%8=0 ∧ lead.length%8=0 := by
  have g (s : Track.Sym Residue.Deck.Letter) :
      (Residue.Deck.wrap s).length%8=0 := by
    rw [Residue.Deck.wrap,Weave.length,Nat.mul_mod_right]
  refine ⟨?_,?_,?_⟩
  case refine_2 => rw [width,Residue.Deck.X,Residue.Deck.cell,g]
  case refine_3 => rw [lead,g]
  rw [width,Residue.Deck.X,Residue.Deck.cell,Residue.Deck.wrap,Weave.length,
    Track.Alphabet.block_length,Script.base]
  have f (n m : Nat) (e : 16*4096≤m) : 80<8*(n+m) := by omega
  apply f
  apply Track.width_lo
  intro h;cases h

theorem phase (j : Nat) : index j%8<2 := by
  obtain ⟨_,u,v⟩ := dimensions
  have g (K r : Nat) (l : K%8=0) (e : r%8=0) : (r+place K j)%8<2 := by
    have a : (j/2*K)%8=0 := by rw [Nat.mul_mod,l];simp
    rw [place];split <;> omega
  exact g _ _ u v

theorem sampledAt (u : Slots) (j : Nat) (h : j<2*u.length) :
    (payload u)[j]?=(tape u)[index j]? := by
  rw [tape,format]
  simp only [List.append_assoc]
  generalize Residue.Deck.middle reverse (0:Fin 4) ++ _ = v
  have z : u.length*width≤(field u++v).length := by
    rw [List.length_append,size];exact Nat.le_add_right _ _
  rw [←read u v,selectAt _ dimensions.1 _ _ z j h,index,
    List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem heads (u : Slots) (j : Nat) (d : Bool) (h : (payload u)[j]?=some d) :
    head (tape u) (index j)=some d ∧
    head (tape u) ((tape u).length+(12*(index j/8)+2+index j%8))=some d := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [(payloadShape u).1] at l
  exact twice (u:=command reverse 0 u) ((sampledAt u j l).symm.trans h) (phase _)

end Rule30.TrackBeacon.Shuffle
