import Rule30.ForwardLoomBobbinDrift

/-! Under cursor four the letters 0, 4 and 2 cycle, acquiring one
extra 1 every third sweep. Choose a marker ending in zero after any
required waiting time. Account for every extra one in advance. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
set_option Elab.async false

def prior (r : Digit) : Digit := if r==0 then 2 else if r==2 then 4 else 0
def carry (r : Digit) : Nat := if r==2 then 1 else 0

def bead : Nat → Digit
  | 0 => 0
  | n+1 => prior (bead n)

def drift : Nat → Nat
  | 0 => 0
  | n+1 => carry (bead n)+drift n

theorem letters (n : Nat) : bead n=0 ∨ bead n=2 ∨ bead n=4 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n _ =>
    exact (show ∀r : Digit, prior r=0 ∨ prior r=2 ∨ prior r=4 by decide) (bead n)

theorem bead_ok (n : Nat) : Wait n [bead n] (ones (drift n)++[0]) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have f : ∀r : Digit, r=0 ∨ r=2 ∨ r=4 →
        send 4 [prior r]=⟨4,ones (carry r)++[r]⟩ := by decide
    have a := (Sends.row (f _ (letters n))).thenRun
      (Sends.join (hold n (carry (bead n))) ih)
    rw [←List.append_assoc,ones,ones,List.replicate_append_replicate] at a
    rw [Wait,show flat (n+1)=[4]++flat n by rw [flat,List.replicate_succ];rfl]
    exact a

theorem phase_sum (n k : Nat) : phase (n+k)=phase n+phase k := by
  induction k with
  | zero => exact (show ∀r : Digit,r=r+phase 0 by decide) _
  | succ k ih =>
    rw [Nat.add_succ,phase.add,ih,phase.add]
    exact (show ∀r d : Digit,r+d+1=r+(d+1) by decide) _ _

theorem arrive (p q : Digit) : p+phase (distance p q)=q := by decide +revert

def lead (m : Nat) (p q : Digit) := distance p (q-phase m)

theorem arrive_late (m : Nat) (p q : Digit) : p+phase (lead m p q+m)=q := by
  rw [phase_sum,show ∀r d e : Digit,r+(d+e)=r+d+e by decide,lead,arrive]
  exact (show ∀d e : Digit,d-e+e=d by decide) _ _

def token (n : Nat) (p r : Digit) := ones (lead (drift n) p (r+3))++[bead n]

def Printed (n : Nat) (p q : Digit) (u v : Tape) :=
  Sends (flat n++[1,p]) u (flat n++[1,q]) v

theorem token_ok (n : Nat) (p r : Digit) : Printed n p (r+3) (token n p r) [r] := by
  let k := lead (drift n) p (r+3)
  have h := (hold n k).join (bead_ok n)
  rw [←List.append_assoc,ones,ones,List.replicate_append_replicate] at h
  have a : send 1 (ones (k+drift n)++[0])=⟨1,shifts (k+drift n)++[1]⟩ := by
    rw [send.append,second];rfl
  have b : send p (shifts (k+drift n)++[1])=⟨r+3,[r]⟩ := by
    rw [send.append,moved,show p+phase (k+drift n)=r+3 from arrive_late _ _ _]
    change pre [] (send (r+3) [1])=_
    rw [(show ∀d : Digit,send (d+3) [1]=⟨d+3,[d]⟩ by decide) r]
    rfl
  exact Sends.thenRun h ((Sends.row a).thenRun (Sends.row b))

def encode (n : Nat) : Digit → Tape → Tape
  | p,[] => ones (distance p 4)
  | p,r::w => token n p r++encode n (r+3) w

theorem encode_ok (n : Nat) (p : Digit) (w : Tape) :
    Printed n p 4 (encode n p w) w := by
  induction w generalizing p with
  | nil =>
    have b := moved p (distance p 4)
    rw [arrive] at b
    exact Sends.thenRun (hold n _) ((Sends.row (second _)).thenRun (Sends.row b))
  | cons r w ih => exact Sends.join (token_ok n p r) (ih _)

theorem dist_le (p q : Digit) : distance p q≤4 := by decide +revert

theorem encode_size (n : Nat) (p : Digit) (w : Tape) :
    (encode n p w).length≤5*w.length+4 := by
  induction w generalizing p with
  | nil => rw [encode,ones,List.length_replicate];exact dist_le _ _
  | cons r w ih =>
    simp only [encode,token,ones,lead,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    have a := dist_le p (r+3-phase (drift n))
    have b := ih (r+3)
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
