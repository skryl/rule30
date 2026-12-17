import Rule30.PentaTollEastStrikeGridFifoCadenceDropStation

/-! A finite scan determines the placement from an unknown-start
recording. The candidate bounds and both clock words are checked
before any proposed coordinate is passed on to the user of the scan. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1400

def ask (t j : Nat) := request (location (j/8) (j%8)) t
def size (cut n : Nat) := 8*(bound cut n+1)
def enough (cut n : Nat) (v : Word) :=
  Bare.present cut v (ask (early cut)) (size cut n) &&
    Bare.present cut v (ask (laterSlot cut)) (size cut n)

def changed (cut : Nat) (v : Word) (n : Nat) :=
  (List.range 8).any fun i =>
    play v (ask (early cut) (8*n+i)-cut) != play v (ask (laterSlot cut) (8*n+i)-cut)

def found (cut n : Nat) (v : Word) :=
  enough cut n v && changed cut v n &&
    ((List.range (bound cut n+1)).all fun m => decide (m≤n) || !changed cut v m)

def scan (go : Needle.Task) (cut : Nat) (v : Word) :=
  (List.range v.length).any fun n => found cut n v && go cut n v

def observe (go : Needle.Task) := monitor (scan go)

variable {y : Row} {d : Nat} (g : Placed y d)
include g

theorem actual (cut n u t : Nat) (l : early cut≤t)
    (a : Bare.present cut (segment (trace y) cut u) (ask t) (size cut n)=true)
    (m i : Nat) (h : m≤bound cut n) (b : i<8) :
    play (segment (trace y) cut u) (ask t (8*m+i)-cut)=run y t (location m i) := by
  simp only [Bare.present,List.all_eq_true,List.mem_range,decide_eq_true_eq,segmentLength] at a
  have e := a (8*m+i) (by unfold size;omega)
  have q : ask t (8*m+i)=request (location m i) t := by
    rw [ask,show (8*m+i)/8=m by omega,show (8*m+i)%8=i by omega]
  obtain ⟨v,f⟩ := late y (clear g) cut (location m i) t (by unfold early at l;unfold location;omega)
  rw [q] at e ⊢
  exact (segmentAt _ _ _ _ (Nat.le_of_lt v) e).trans f

theorem check (cut n u : Nat) (a : enough cut n (segment (trace y) cut u)=true)
    (m : Nat) (h : m≤bound cut n) :
    changed cut (segment (trace y) cut u) m=true ↔ Change y cut m := by
  rw [enough,Bool.and_eq_true] at a
  have p := actual g cut n u _ (Nat.le_refl _) a.1
  have q := actual g cut n u _ (by unfold early laterSlot;omega) a.2
  simp only [changed,List.any_eq_true,List.mem_range,bne_iff_ne,Change]
  constructor <;> rintro ⟨i,l,b⟩ <;> refine ⟨i,l,?_⟩
  · rwa [p _ _ h l,q _ _ h l] at b
  rwa [p _ _ h l,q _ _ h l]

theorem certified (cut n u : Nat) :
    found cut n (segment (trace y) cut u)=true ↔
      enough cut n (segment (trace y) cut u)=true ∧ n=d := by
  simp only [found,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  rw [←unique g cut n]
  constructor
  · rintro ⟨⟨a,e⟩,f⟩
    refine ⟨a,(check g cut n u a n (by unfold bound;omega)).mp e,?_⟩
    intro m l r b
    rcases f m (by omega) with v|v
    · omega
    rw [(check g cut n u a m r).mpr b] at v
    contradiction
  rintro ⟨a,e,f⟩
  refine ⟨⟨a,(check g cut n u a n (by unfold bound;omega)).mpr e⟩,?_⟩
  intro m l
  by_cases h : m≤n
  · exact .inl h
  exact .inr (Bool.eq_false_iff.mpr (fun b => f m (by omega) (by omega)
    ((check g cut n u a m (by omega)).mp b)))

theorem valid (go : Needle.Task) (cut t : Nat)
    (h : observe go (segment (trace y) cut t)=true) :
    go cut d (segment (trace y) cut t)=true := by
  have e := understood _ _ _ (scan go) h
  simp only [scan,List.any_eq_true,Bool.and_eq_true] at e
  obtain ⟨n,_,f,b⟩ := e
  rwa [((certified g cut n t).mp f).2] at b

theorem sufficient (go : Needle.Task) (cut : Nat)
    (h : ∃v,∀t,v≤t → go cut d (segment (trace y) cut t)=true) :
    ∃v,∀t,v≤t → observe go (segment (trace y) cut t)=true := by
  obtain ⟨x,w,e⟩ := g.station
  have l := clear g
  rw [e] at l
  rw [e]
  apply eventual w (8*d) cut l (scan go)
  rw [←e]
  obtain ⟨u,r⟩ := h
  obtain ⟨i,a⟩ := Bare.available cut (trace y) (ask (early cut)) (size cut d)
  obtain ⟨j,b⟩ := Bare.available cut (trace y) (ask (laterSlot cut)) (size cut d)
  refine ⟨i+j+u+d+1,?_⟩
  intro t v
  simp only [scan,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength]
  exact ⟨d,by omega,(certified g cut d t).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨a t (by omega),b t (by omega)⟩,rfl⟩,r t (by omega)⟩

def located (n : Nat) := observe (fun _ d _ => decide (d=n))

theorem identifies (cut n : Nat) :
    (∃u,located n (segment (trace y) cut u)=true) ↔ n=d := by
  constructor
  · rintro ⟨u,h⟩
    have e := valid g (fun _ k _ => decide (k=n)) cut u h
    exact (of_decide_eq_true e).symm
  rintro rfl
  obtain ⟨u,b⟩ := sufficient g (fun _ k _ => decide (k=n)) cut ⟨0,fun _ _ => by simp⟩
  exact ⟨u,b u (Nat.le_refl _)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
