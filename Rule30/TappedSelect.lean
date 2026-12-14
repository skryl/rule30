import Rule30.TappedPhysical

/-!
At *every* height, a fresh selector chooses exactly one of two raw
writes. A two- or four-round change at a subsequent tap then depends
on precisely the chosen new bit. The precondition fixes one B bit.
No conditions on D or Z are required.
-/
namespace Rule30.Ruler.Tapped
namespace Tracks

variable (q : Tracks)

def delta (f : Stream) (s k : Nat) := f k ^^ f (k+s)
def splitAt (s k : Nat) := delta q.b s k ^^ delta q.d s k

private theorem odd :
    (q.splitAt 1 0 ^^ q.splitAt 1 1 ^^ q.splitAt 1 2 ^^ q.splitAt 1 3)=true := by
  unfold splitAt delta
  rw [q.b2.double 0,q.d4 0]
  exact (show ∀ a b c d w x y z : Bool,
    (((a ^^ b) ^^ (w ^^ x)) ^^ ((b ^^ c) ^^ (x ^^ y)) ^^
     ((c ^^ d) ^^ (y ^^ z)) ^^ ((d ^^ a) ^^ (z ^^ !w)))=true
      by decide +kernel) _ _ _ _ _ _ _ _

private theorem period (s k : Nat) : q.splitAt s (k+4)=q.splitAt s k := by
  unfold splitAt delta
  rw [show k+4+s=k+s+4 by omega,q.b2.double k,q.b2.double (k+s),q.d4,q.d4]
  cases q.d k <;> cases q.d (k+s) <;> rfl

private theorem triple (k : Nat) : q.splitAt 3 (k+1)= !q.splitAt 1 k := by
  unfold splitAt delta
  rw [show k+1+3=k+4 by omega,q.b2.double k,q.d4]
  exact (show ∀ a b c d : Bool,
    ((b ^^ a) ^^ (d ^^ !c)) = !((a ^^ b) ^^ (c ^^ d)) by decide) _ _ _ _

private theorem exceptional : ∃ s, (s=1 ∨ s=3) ∧ ∃ r < 4, ∀ j < 4,
    q.splitAt s j=false → j=r := by
  have e (a b c d : Bool) (h : (a ^^ b ^^ c ^^ d)=true) :
      (b=true ∧ c=true ∧ d=true) ∨ (a=true ∧ c=true ∧ d=true) ∨
      (a=true ∧ b=true ∧ d=true) ∨ (a=true ∧ b=true ∧ c=true) ∨
      (a=false ∧ b=false ∧ c=false) ∨ (b=false ∧ c=false ∧ d=false) ∨
      (a=false ∧ c=false ∧ d=false) ∨ (a=false ∧ b=false ∧ d=false) := by
    decide +revert +kernel
  have t0 : q.splitAt 3 0= !q.splitAt 1 3 := (q.period 3 0).symm.trans (q.triple 3)
  have t1 : q.splitAt 3 1= !q.splitAt 1 0 := q.triple 0
  have t2 : q.splitAt 3 2= !q.splitAt 1 1 := q.triple 1
  have t3 : q.splitAt 3 3= !q.splitAt 1 2 := q.triple 2
  rcases e _ _ _ _ q.odd with z|z|z|z|z|z|z|z
  · refine ⟨1,.inl rfl,0,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z]
  · refine ⟨1,.inl rfl,1,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z]
  · refine ⟨1,.inl rfl,2,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z]
  · refine ⟨1,.inl rfl,3,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z]
  · refine ⟨3,.inr rfl,0,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z,t0,t1,t2,t3]
  · refine ⟨3,.inr rfl,1,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z,t0,t1,t2,t3]
  · refine ⟨3,.inr rfl,2,by decide,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z,t0,t1,t2,t3]
  refine ⟨3,.inr rfl,3,by decide,?_⟩
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp [z,t0,t1,t2,t3]

private theorem turn {s : Nat} (hs : s=1 ∨ s=3) :
    Anti (delta q.b s) 1 := by
  intro k
  unfold delta
  rcases hs with rfl|rfl
  · rw [show k+1+1=k+2 by omega,q.b2]
    cases q.b k <;> cases q.b (k+1) <;> rfl
  rw [show k+1+3=k+(2+2) by omega,q.b2.double,show k+3=k+1+2 by omega,q.b2]
  cases q.b k <;> cases q.b (k+1) <;> rfl

private theorem copy {p r : Stream} (a : Anti p 1) (b : Anti r 1) (k : Nat) :
    p k=(r k ^^ (p 0 ^^ r 0)) := by
  induction k with
  | zero => cases p 0 <;> cases r 0 <;> rfl
  | succ k ih =>
    rw [a,b,ih]
    cases r k <;> cases (p 0 ^^ r 0) <;> rfl

def Routes (s : Nat) (base polarity : Bool) :=
  ∀ k, q.b k=base →
    q.b (k+s) = (q.b k ^^ (q.a k ^^ polarity)) ∧
    q.d (k+s) = (q.d k ^^ !(q.a k ^^ polarity))

theorem choose : ∃ s, (s=1 ∨ s=3) ∧ ∃ base polarity, q.Routes s base polarity := by
  obtain ⟨s,hs,r,_,ex⟩ := q.exceptional
  have gate (k : Nat) (a : q.b k= !q.b r) : q.splitAt s k=true := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k<4
      · cases v : q.splitAt s k
        · rw [ex k small v] at a
          simp at a
        rfl
      obtain ⟨i,rfl⟩ : ∃ i, k=i+4 := ⟨k-4,by omega⟩
      rw [q.period,ih i (by omega) ((q.b2.double i).symm.trans a)]
  refine ⟨s,hs,!q.b r,delta q.b s 0 ^^ q.a 0,?_⟩
  intro k hk
  have a := copy (q.turn hs) q.a1 k
  have b := gate k hk
  unfold splitAt delta at b
  exact (show ∀ x y z t a : Bool, (x ^^ y)=a → ((x ^^ y) ^^ (z ^^ t))=true →
      y=(x ^^ a) ∧ t=(z ^^ !a) by decide) _ _ _ _ _ a b


private theorem echo {f : Stream} {n : Nat} (h : Anti f (n+n)) :
    Anti (delta f n) n := by
  intro k
  rw [delta,delta,Nat.add_assoc,h]
  cases f k <;> cases f (k+n) <;> rfl

private theorem either (a : Bool) : ∃ k < 2, q.a k=a := by
  by_cases eq : q.a 0=a
  · exact ⟨0,by decide,eq⟩
  exact ⟨1,by decide,(q.a1 0).trans
    ((show ∀ p q : Bool, p≠q → (!p)=q by decide) _ _ eq)⟩

private theorem fit {f : Stream} {k : Nat} (hk : k<2)
    (per : ∀ j, f (j+4)=f j) (eq : f k=f (k+2)) :
    ∀ n, q.a n=q.a k → f n=f k := by
  intro n a
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases wide : 4≤n
    · obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
      rw [per]
      rw [show m+4=m+(1+1)+(1+1) by omega,q.a1.double,q.a1.double] at a
      exact ih m (by omega) a
    have p : n%2=k%2 := by
      have same : q.u n=q.u k := by rw [u,u,a]
      rw [lowX,lowX,decide_eq_decide] at same
      omega
    rcases (show n=k ∨ n=k+2 by omega) with rfl|rfl
    · rfl
    exact eq.symm

def RereadB (a c : Bool) :=
  ∀ n, q.a n=a → q.d (n+2)=(q.d n ^^ (q.b n ^^ c))

def RereadD (a : Bool) (lag : Nat) (c : Bool) :=
  ∀ n, q.a n=a → q.z (n+lag+4)=(q.z (n+lag) ^^ (q.d n ^^ c))

theorem readB (a : Bool) : ∃ c, q.RereadB a c := by
  let f : Stream := fun k => delta q.d 2 k ^^ q.b k
  have same (n : Nat) : f (n+2)=f n := by
    unfold f
    rw [echo (n:=2) q.d4,q.b2]
    cases delta q.d 2 n <;> cases q.b n <;> rfl
  obtain ⟨k,lt,e⟩ := q.either a
  refine ⟨f k,?_⟩
  intro n h
  have eq := q.fit (f:=f) lt
    (fun j => (same (j+2)).trans (same j)) (same k).symm n (h.trans e.symm)
  exact (show ∀ x y z c : Bool, ((x ^^ y) ^^ z)=c → y=(x ^^ (z ^^ c))
    by decide) _ _ _ _ eq

theorem readD (a : Bool) : ∃ lag, (lag=0 ∨ lag=2) ∧ ∃ c, q.RereadD a lag c := by
  let f (lag : Nat) : Stream := fun k => delta q.z 4 (k+lag) ^^ q.d k
  have flip : Anti (delta q.z 4) 4 := echo q.z8
  have same (lag n : Nat) : f lag (n+4)=f lag n := by
    unfold f
    rw [show n+4+lag=n+lag+4 by omega,flip,q.d4]
    cases delta q.z 4 (n+lag) <;> cases q.d n <;> rfl
  obtain ⟨k,lt,e⟩ := q.either a
  have choice : ∃ lag, (lag=0 ∨ lag=2) ∧ f lag k=f lag (k+2) := by
    by_cases eq : f 0 k=f 0 (k+2)
    · exact ⟨0,.inl rfl,eq⟩
    refine ⟨2,.inr rfl,?_⟩
    unfold f
    rw [show k+2+2=k+4 by omega,flip]
    exact (show ∀ p q r s : Bool, (p ^^ r) ≠ (q ^^ s) → (q ^^ r)=(!p ^^ s)
      by decide) _ _ _ _ eq
  obtain ⟨lag,l,eq⟩ := choice
  refine ⟨lag,l,f lag k,?_⟩
  intro n h
  have v := q.fit lt (same lag) eq n (h.trans e.symm)
  exact (show ∀ x y z c : Bool, ((x ^^ y) ^^ z)=c → y=(x ^^ (z ^^ c))
    by decide) _ _ _ _ v

/-- All four physical tap bits are independent over a cycle. -/
theorem all_raw (a b d z : Bool) :
    ∃ k < 16, q.a k=a ∧ q.b k=b ∧ q.d k=d ∧ q.z k=z := by
  obtain ⟨k,lt,p,r,s,h⟩ := q.full (a ^^ q.a 0)
    ((b ^^ q.code.by0) ^^ (q.code.shear && (a ^^ q.a 0))) (d ^^ q.d 0) z
  unfold v at r
  rw [p] at r
  exact ⟨k,lt,(Bool.xor_left_inj ..).mp p,
    (Bool.xor_left_inj ..).mp ((Bool.xor_left_inj ..).mp r),(Bool.xor_left_inj ..).mp s,h⟩

private theorem odd_flip (s n : Nat) (h : s=1 ∨ s=3) :
    q.a (n+s)= !q.a n := by
  rcases h with rfl|rfl
  · exact q.a1 n
  rw [show n+3=n+1+(1+1) by omega,q.a1.double,q.a1]

structure Choice where
  stride : Nat
  base : Bool
  polarity : Bool
  lag : Nat
  left : Bool
  right : Bool

structure Works (p : Choice) : Prop where
  stride : p.stride=1 ∨ p.stride=3
  lag : p.lag=0 ∨ p.lag=2
  write : q.Routes p.stride p.base p.polarity
  left : q.RereadB p.polarity p.left
  right : q.RereadD (!p.polarity) p.lag p.right

theorem configure : ∃ p, q.Works p := by
  obtain ⟨s,stride,b,a,r⟩ := q.choose
  obtain ⟨l,x⟩ := q.readB a
  obtain ⟨u,lag,h,y⟩ := q.readD (!a)
  exact ⟨⟨s,b,a,u,l,h⟩,stride,lag,r,x,y⟩

/-- Starting with an actual write to A, use A to choose between B
and D. The next read consumes exactly the selected new value. -/
theorem route {p : Choice} (h : q.Works p) (n : Nat) (armed : q.b (n+1)=p.base) :
    let k := n+1
    let t := k+p.stride
    let sel := q.a k ^^ p.polarity
    q.a k= !q.a n ∧
    q.b t=(q.b k ^^ sel) ∧ q.d t=(q.d k ^^ !sel) ∧
    (sel=true → q.d (t+2)=(q.d t ^^ (q.b t ^^ p.left))) ∧
    (sel=false → q.z (t+p.lag+4)=(q.z (t+p.lag) ^^ (q.d t ^^ p.right))) := by
  obtain ⟨x,y⟩ := h.write (n+1) armed
  refine ⟨q.a1 n,x,y,?_,?_⟩
  · intro e
    apply h.left
    rw [q.odd_flip _ _ h.stride]
    exact (show ∀ a b : Bool, (a ^^ b)=true → (!a)=b by decide) _ _ e
  intro e
  apply h.right
  rw [q.odd_flip _ _ h.stride]
  exact (show ∀ a b : Bool, (a ^^ b)=false → (!a)=(!b) by decide) _ _ e

end Tracks
end Rule30.Ruler.Tapped
