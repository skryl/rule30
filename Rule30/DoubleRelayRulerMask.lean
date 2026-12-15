import Rule30.DoubleRelayBits

/-!
A single fixed, automatic background for every binary division.
At height 2k−1 above one, omit one inversion when k has an even
number of trailing zeroes. No digit of the input is queried.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up parity upper span)

def ruler (k : Nat) : Bool :=
  if k=0 then false else if k%2=1 then true else !ruler (k/2)
termination_by k
decreasing_by omega

theorem double (k : Nat) (h : 0<k) : ruler (2*k)=(!ruler k) := by
  rw [ruler,if_neg (by omega),if_neg (by omega),show 2*k/2=k by omega]

theorem single (k : Nat) : ruler (2*k+1)=true := by
  rw [ruler,if_neg (by omega),if_pos (by omega)]

theorem difference (k : Nat) (h : 1<k) :
    ruler k=(parity k ^^ parity (k-1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : k%2=1
    · obtain ⟨j,rfl⟩ : ∃ j, k=2*j+1 := ⟨k/2,by omega⟩
      rw [single,RelayBits.unequal _ (by omega),Nat.add_sub_cancel,RelayBits.even]
      cases parity j <;> rfl
    obtain ⟨j,rfl⟩ : ∃ j, k=2*j := ⟨k/2,by omega⟩
    by_cases b : j=1
    · subst j
      rw [double _ (by decide),show ruler 1=true from single 0,
        RelayBits.even,show 2*1-1=1 by decide,Bool.xor_self];rfl
    rw [double _ (by omega),ih j (by omega) (by omega),RelayBits.even,
      show 2*j-1=2*(j-1)+1 by omega,RelayBits.unequal _ (by omega)]
    cases parity j <;> cases parity (j-1) <;> rfl

def mark (h : Nat) := if 1<h ∧ h%2=1 then ruler ((h+1)/2) else false

theorem train (h : Nat) : mark h=(parity ((h+1)/2) ^^ parity (h/2)) := by
  rw [mark]
  split
  · rw [difference _ (by omega),show (h+1)/2-1=h/2 by omega]
  by_cases e : h=1
  · subst h
    change false=(parity 1 ^^ parity 0)
    rw [RelayBits.one,parity,if_pos (by decide)];rfl
  rw [show (h+1)/2=h/2 by omega,Bool.xor_self]

def mask : RelayTrack.Mask
  | .pair _ _ => false
  | .send h p => if h≤2*p then mark h else false

theorem background (d h : Nat) (s : h≤2*d) : mask (.send h (3*d-h))=mark h := by
  rw [mask,if_pos (by omega)]

theorem blank (d h : Nat) (s : 2*d<h) : mask (.send h (3*d-h))=false := by
  rw [mask,if_neg (by omega)]

def bias (a : Stage) : Bool :=
  if a.left≤2*a.magnitude then parity a.magnitude ^^ parity ((a.left+1)/2) else false

theorem pair (x y : Nat) : bias (.pair x y)=false := by
  rw [bias,Stage.magnitude,Stage.left,upper,span]
  split
  · rw [show gap x y=0 by omega,show min x y=0 by omega];exact Bool.xor_self _
  rfl

theorem entry (w : Nat) (h : 0<w) : bias (Stage.entry w)=false := by
  rw [bias,Stage.entry_size w h,Stage.entry_group w h,if_pos (by omega),
    show (2*w+1)/2=w by omega,Bool.xor_self]

theorem last (a : Stage) (h : a.left=0) : bias a=false := by
  rcases a.active.mp h with rfl|rfl
  · exact pair _ _
  rw [bias,Stage.magnitude,Stage.left,if_pos (by decide)];exact Bool.xor_self _

variable {d : Nat} {a : Stage}

theorem level (p : Stage.Legal d a) :
    bias a=if a.left≤2*d then parity a.magnitude ^^ parity ((a.left+1)/2) else false := by
  rw [bias]
  have eq : a.left≤2*a.magnitude ↔ a.left≤2*d := by
    cases a
    case' pair x y => exact (show gap x y=d from p) ▸ Iff.rfl
    case' collect r u => change r+u+2=d at p;rw [Stage.magnitude,p]
    case' done => simp [Stage.left]
    all_goals
      have b := RelayBits.Prefix.bounds p
      rw [Stage.left,Stage.magnitude]
      rw [Stage.magnitude] at b
      omega
  simp only [eq]

theorem picked (p : Stage.Legal d a) (g : Bool) (l : 0<a.left) :
    RelayTrack.pick mask (a.raw d) (g ^^ bias a)=(a.pick g ^^ bias a.next) := by
  by_cases v : ∃ i j, a=.pair i j
  · obtain ⟨i,j,rfl⟩ := v
    have u : bias (Stage.pair i j).next=false := by
      rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
        simp [Stage.next,pair,bias,Stage.left,Stage.magnitude,slots,up,gap] <;> omega
    rw [pair,u,Bool.xor_false,Bool.xor_false,← Stage.picked p,RelayTrack.pick,
      RelayTrack.pick,Stage.mask,Stage.recover p]
    rfl
  have q : Stage.Later a := fun i j e => v ⟨i,j,e⟩
  have small := Stage.short p q
  have sel : a.pick g=(g ^^ a.turn) := by
    cases a <;> first | rfl | exact False.elim (q _ _ rfl)
  rw [RelayTrack.pick,q.raw,Ferry.Job.pick,sel,level p,level (p.step l),Stage.parity_next _ l]
  have z := Stage.lower _ l
  by_cases h : a.left≤2*d
  · rw [span,background _ _ h,train,if_pos h,if_pos (by omega),
      show (a.next.left+1)/2=a.left/2 by omega]
    cases g <;> cases a.turn <;> cases parity a.magnitude <;>
      cases parity ((a.left+1)/2) <;> cases parity (a.left/2) <;> rfl
  have c : ∃ r u, a=.collect r u := by
    cases a
    case' pair i j => exact False.elim (q _ _ rfl)
    case' collect r u => exact ⟨r,u,rfl⟩
    case' done => simp [Stage.left] at h
    all_goals
      have b := RelayBits.Prefix.bounds p
      rw [Stage.left] at h
      rw [Stage.magnitude] at b
      omega
  obtain ⟨r,u,rfl⟩ := c
  rw [span,blank _ _ (by omega),if_neg h,show (Stage.collect r u).turn=false from rfl,Bool.xor_false,Bool.xor_false,Bool.xor_false]
  change r+u+2=d at p
  cases r
  · rw [Stage.next,Stage.entry_size _ (by omega),Stage.magnitude,
      show (2*(u+2)+1)/2=0+u+2 by omega,Bool.xor_self]
    simp
  rw [Stage.next,Stage.left,if_neg (by omega),Bool.xor_false]

end Rule30.Two.RelayRuler
