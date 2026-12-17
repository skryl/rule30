import Rule30.TrackLyricWestProbeTapsDates

/-! Adjacent eastbound and westbound pipelines. The transport
runs continuously. A marker selects the useful message from
each sweep. A wire between consecutive taps is transparent. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 1500

variable {α : Type} {i x m S t : Nat}

def push (z : Nat → α) (f : Nat → Nat → α → α) : Nat → Nat → α
  | t,0 => z t
  | 0,_+1 => z 0
  | t+1,x+1 => f t x (push z f t x)
def pull (stop : Nat → Nat → Bool) (z : Nat → Nat → α)
    (f : Nat → Nat → α → α) : Nat → Nat → α
  | 0,x => z 0 x
  | t+1,x => if stop (t+1) x then z (t+1) x else f (t+1) x (pull stop z f t (x+1))

theorem across (v : Nat → α) (l : i≤m) (h : ∀j,i≤j → j<m → v (j+1)=v j) :
    v m=v i := by
  induction l with
  | refl => rfl
  | @step j l ih =>
    change i≤j at l
    rw [h j l (by omega)]
    exact ih (fun k p q => h _ p (by omega))

theorem out (z : Nat → α) (f : Nat → Nat → α → α) (w : Nat → α)
    (start : z S=w 0)
    (on : ∀i,i<m → f (S+site i) (site i) (w i)=w (i+1))
    (wire : ∀i x,i<m → site i<x → x<site (i+1) → ∀q,f (S+x) x q=q)
    (l : i≤m) : push z f (S+site i) (site i)=w i := by
  induction i with
  | zero => rw [site,Nat.add_zero,push,start]
  | succ i ih =>
    have a : i<m := by omega
    have k := across (fun x => push z f (S+x) x) (growing i)
      (fun x p q => by
        dsimp only
        rw [←Nat.add_assoc,push,wire i _ a p q])
    dsimp only at k
    rw [k,Nat.add_succ,push,ih (by omega),on _ a]

theorem inward (stop : Nat → Nat → Bool) (z : Nat → Nat → α)
    (f : Nat → Nat → α → α) (w : Nat → α)
    (late : site m<S)
    (gate : ∀x,x≤site m → (stop (S-x) x=true ↔ x=site m))
    (start : z (S-site m) (site m)=w m)
    (on : ∀i,i<m → f (S-site i) (site i) (w (i+1))=w i)
    (wire : ∀i x,i<m → site i<x → x<site (i+1) → ∀q,f (S-x) x q=q)
    (l : i≤m) : pull stop z f (S-site i) (site i)=w i := by
  let v (x : Nat) := pull stop z f (S-x) x
  have move (x : Nat) (e : x<site m) : v x=f (S-x) x (v (x+1)) := by
    have n : stop (S-x) x≠true := mt (gate x (by omega)).mp (by omega)
    have a : S-x=S-(x+1)+1 := by omega
    rw [a] at n
    unfold v
    rw [a,pull,if_neg n]
  change v (site i)=w i
  generalize e : m-i=n
  induction n generalizing i with
  | zero =>
    have : i=m := by omega
    subst i
    have a := (gate _ (Nat.le_refl _)).mpr rfl
    have b : S-site m=S-site m-1+1 := by omega
    unfold v
    rw [b] at a ⊢
    rw [pull,if_pos a,←b,start]
  | succ n ih =>
    have r : i<m := by omega
    have k := mono (show i+1≤m by omega)
    have g := growing i
    have u := across v g (fun x p q => (move x (by omega)).trans
      (wire i x r p q _)|>.symm)
    rw [move _ (by omega),←u,ih (i:=i+1) (by omega) (by omega),on _ r]

theorem transparent (a : site i<x) (b : x<site (i+1)) (l : x≤t) :
    (array t x).tap=false := by
  rw [array,if_pos l,bank i _ (Nat.le_of_lt a) b,if_neg (by omega)]
  rfl

theorem present (e : 2^i≤t-2*site i) : (array (t-site i) (site i)).tap=true := by
  rw [tapValue i t e];rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
