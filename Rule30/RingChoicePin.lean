import Rule30.RingChoiceFilter

/-!
Keep one polarity on all low inputs. High data may be accompanied by
either polarity, since the other input cannot affect their OR.
-/
namespace Rule30.RingChoice.Filter
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Channel := Nat → Nat → Bool
variable {x y z : Word} {ix : List Nat} {f g : Channel} {r k : Nat}

theorem Accept.select (e : Accept x y z) (a : x.length=y.length)
    (b : x.length=z.length) (m : Word) :
    Accept (pick m x) (pick m y) (pick m z) := by
  induction m generalizing x y z with
  | nil => simp [pick,Accept]
  | cons c m ih =>
    cases x with
    | nil => cases c <;> simp [pick,Accept]
    | cons u x =>
      obtain ⟨v,y,rfl⟩ := List.exists_cons_of_ne_nil (show y≠[] by intro t;simp [t] at a)
      obtain ⟨w,z,rfl⟩ := List.exists_cons_of_ne_nil (show z≠[] by intro t;simp [t] at b)
      obtain ⟨h,l⟩ := (cons _ _ _).mp e
      have t := ih l (by simpa using a) (by simpa using b)
      cases c
      · exact t
      exact (cons _ _ _).mpr ⟨h,t⟩

theorem extend {α : Type} [Inhabited α] (m : Word) (v : List α) (h : v.length=pop m) :
    ∃ w : List α, w.length=m.length ∧ pick m w=v := by
  induction m generalizing v with
  | nil =>
    have := List.length_eq_zero_iff.mp h
    exact ⟨[],rfl,this.symm⟩
  | cons b m ih =>
    cases b with
    | false =>
      obtain ⟨w,l,e⟩ := ih v (by simpa [pop] using h)
      exact ⟨default::w,by simp [l],e⟩
    | true =>
      obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (show v≠[] by intro t;simp [t,pop] at h)
      obtain ⟨w,l,e⟩ := ih v (by simpa [pop] using h)
      exact ⟨a::w,by simp [l],by simp [pick,e]⟩

def Sync (f g : Channel) (r : Nat) (ix : List Nat) (z : Word) :=
  ix.length=z.length ∧ ∀ w : Word,w.length=ix.length →
    ∃ i<r, ix.map (f i)=w ∧ Accept w (ix.map (g i)) z

theorem Sync.select (s : Sync f g r ix z) (m : Word) (l : m.length=ix.length) :
    Sync f g r (pick m ix) (pick m z) := by
  have a := (picked m ix l.symm).2
  refine ⟨a.trans (picked m z (l.trans s.1).symm).2.symm,?_⟩
  intro w h
  obtain ⟨v,t,q⟩ := extend m w (h.trans a)
  obtain ⟨i,b,c,d⟩ := s.2 v (t.trans l)
  have p := d.select (by simp [t,l]) ((t.trans l).trans s.1) m
  rw [q,pick_map] at p
  exact ⟨i,b,by rw [←pick_map,c,q],p⟩

theorem shrink (s : Free f r ix) (g : Channel) (p : 0<k) (e : ix.length=16*k) :
    ∃ js : List Nat, js.Sublist ix ∧ 2*k≤js.length ∧ ∃ z,Sync f g r js z := by
  classical
  let addr (x : Word) := if h : x.length=ix.length then Classical.choose (s x h) else 0
  let t (x : Word) := ix.map (g (addr x))
  obtain ⟨z,m,a,b,c,d⟩ := useful k p t (by intros;simp [t,e])
  have l := picked m ix (e.trans b.symm)
  refine ⟨_,l.1,by rw [l.2];exact c,pick m z,
    l.2.trans (picked m z (a.trans b.symm)).2.symm,?_⟩
  intro w h
  obtain ⟨v,u,o,q⟩ := d w (h.trans l.2)
  have len := (u.trans b).trans e.symm
  have ad : addr v<r ∧ ix.map (f (addr v))=v := by
    simp only [addr,dif_pos len]
    exact Classical.choose_spec (s v len)
  have j := Accept.select (x:=v) (y:=t v) (z:=z) o (by simp [len,t]) (by omega) m
  rw [q] at j
  unfold t at j
  rw [pick_map] at j
  exact ⟨addr v,ad.1,by rw [←pick_map,ad.2,q],j⟩

def mask (b : Bool) (z : Word) := z.map (· == b)

theorem extract (z : Word) (b : Bool) :
    pick (mask b z) z=List.replicate (pop (mask b z)) b := by
  induction z with
  | nil => rfl
  | cons u z ih =>
    cases b <;> cases u <;> simp [mask,pop,pick,List.replicate_succ] at * <;> exact ih

theorem sum (z : Word) : pop (mask false z)+pop (mask true z)=z.length := by
  induction z with
  | nil => rfl
  | cons u z ih =>
    cases u <;> simp [mask,pop] at * <;> omega

def Ready (f g : Channel) (r : Nat) (ix : List Nat) (b : Bool) :=
  ∀ w : Word,w.length=ix.length →
    ∃ i<r,ix.map (f i)=w ∧ ∀ j∈ix,f i j=false → g i j=b

theorem Ready.limit {b : Bool} (a : Ready f g r ix b) (h : k≤ix.length) :
    Ready f g r (ix.take k) b := by
  intro w e
  rw [List.length_take,Nat.min_eq_left h] at e
  obtain ⟨i,l,u,q⟩ := a (w++List.replicate (ix.length-k) false) (by simp;omega)
  exact ⟨i,l,by rw [List.map_take,u,←e,List.take_left],
    fun j m => q j ((List.take_sublist k ix).subset m)⟩

theorem prepare (s : Free f r ix) (g : Channel) (p : 0<k) (e : ix.length=16*k) :
    ∃ js : List Nat, js.Sublist ix ∧ js.length=k ∧ ∃ b,Ready f g r js b := by
  obtain ⟨us,h,a,z,t⟩ := shrink s g p e
  obtain ⟨b,c⟩ : ∃ b,k≤pop (mask b z) := by
    have := sum z
    have l := t.1
    by_cases q : k≤pop (mask true z)
    · exact ⟨true,q⟩
    exact ⟨false,by omega⟩
  let m := mask b z
  have q : m.length=us.length := by simp [m,mask,t.1]
  have d := t.select m q
  obtain ⟨u,v⟩ := picked m us q.symm
  have w : k≤(pick m us).length := by rw [v];exact c
  have y : Ready f g r (pick m us) b := by
    intro x l
    obtain ⟨i,i',rfl,r⟩ := d.2 x l
    refine ⟨i,i',rfl,?_⟩
    intro j mem low
    obtain ⟨n,sn,eq⟩ := List.getElem_of_mem mem
    have p := r n (by simp [List.getElem?_eq_getElem sn,eq,low])
    rw [v] at sn
    rw [show pick m z=List.replicate (pop m) b from extract z b] at p
    simpa [List.getElem?_eq_getElem (by rw [v];exact sn : n<(pick m us).length),
      eq,List.getElem?_replicate, sn] using p
  exact ⟨_,(List.take_sublist k _).trans (u.trans h),by simp [Nat.min_eq_left w],
    b,y.limit w⟩

end Rule30.RingChoice.Filter
