import Rule30.PentaMirrorDriftPiece

/-! Two alternating intervals of rays separate successive launch
points. An interval consists of 26-cell tiles, three or four 102-cell
clocks and a 46-cell phase connector followed by a 26-cell cap. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

def stamp (k : Int) := 69537*k+8
def head (k : Int) := stamp k + k%2
def len (k : Int) := 69538 - 2*(k%2)
def pier (k : Int) := 69160 - 104*(k%2)
def offset (k : Int) := ((1-stamp k)%17).toNat
def rank (u : Int) :=
  2*((u-8)/139074) + if (u-8)%139074<69538 then 0 else 1

theorem ordered (k : Int) : head (k+1)=head k+len k := by
  unfold head stamp len
  omega

theorem index (u : Int) : head (rank u)≤u ∧ u<head (rank u)+len (rank u) := by
  unfold rank head stamp len
  split <;> omega

theorem rankOf (u k : Int) (l : head k≤u) (h : u<head k+len k) : rank u=k := by
  have := index u
  unfold head stamp len at *
  omega

theorem adjust (k : Int) (t : Nat) :
    (t+offset (k+1))%17=(t+offset k+10)%17 := by
  unfold offset stamp
  omega

theorem corresponding (k : Nat) :
    stamp k=send k ∧ head k=early k ∧ (send k+offset k)%17=1 := by
  unfold head offset stamp early send
  omega

theorem bounds (k : Int) :
    69056≤pier k ∧ pier k%26=0 ∧
    pier k+306≤len k-72 ∧ (len k-72-pier k)%102=0 := by
  unfold pier len
  omega

def segment (k : Int) (b : Bool) (t : Nat) (j : Int) : Piece :=
  if j<26 then ⟨.landing b,(25-j).toNat,t⟩
  else if j<52 then ⟨.tile b,(51-j).toNat,t⟩
  else if j<pier k then ⟨.tile false,(25-j%26).toNat,t⟩
  else if j<pier k+102 then ⟨.start,(101-(j-pier k)).toNat,t⟩
  else if j<len k-72 then ⟨.loop,(101-(j-pier k)%102).toNat,t⟩
  else if j<len k-26 then ⟨.turn,(len k-27-j).toNat,t⟩
  else ⟨.cap,(len k-1-j).toNat,t⟩

theorem good (k : Int) (b : Bool) (t : Nat) {j : Int} (l : 0≤j) (h : j<len k) :
    (segment k b t j).valid := by
  have := bounds k
  unfold segment
  (repeat' split) <;> simp only [Piece.valid,width] <;> omega

theorem specialAt (k : Int) (b : Bool) (t : Nat) {j : Int} (l : 0≤j) :
    let p := segment k b t j
    special p.a ∧ p.j+1=width p.a ↔ (j=0 ∧ b=false) ∨ (j=26 ∧ b=true) := by
  dsimp only; cases b <;> unfold segment <;> (repeat' split) <;> simp [special,width] <;> omega

theorem timing (k : Int) (b : Bool) (t : Nat) (j : Int) :
    (segment k b t j).t=t ∧ segment k b (t+1) j=(segment k b t j).next := by
  unfold segment
  (repeat' split) <;> exact ⟨rfl,rfl⟩

end Rule30.Penta.Mirror.Drift
