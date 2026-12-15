import Rule30.Simulation
import Rule30.Front
import Rule30.Locality

/-!
Attach a record in an unconstrained eastern tail. The input occurs once
behind a self-delimiting length. Evolve this isolated record to the
desired location before attaching its rightmost part. If two future
rows agree, the right edge fixes the age of both records, then left
permutivity forces the original words and elapsed times to agree.
-/
namespace Rule30.HistoryTag

abbrev Word := List Bool
def cap (e : Encoding) (w : Word) := e.start w + ↑(e.data w).length
def tip (e : Encoding) (w : Word) := (cap e w).toNat + 2*w.length + 1

def blank : Row := fun _ => false

def seed (w : Word) : Row := fun i =>
  if 0 < i then false
  else if (-i).toNat ≤ w.length then true
  else if (-i).toNat = w.length + 1 then false
  else w[(-i).toNat-w.length-2]?.getD false

def attach (e : Encoding) : Encoding where
  left := e.left
  right := ⟨[false],by decide⟩
  start := e.start
  data w := List.ofFn fun j : Fin (↑(tip e w)+1-e.start w).toNat =>
    let i := e.start w + ↑j.val
    if i < cap e w then e.row w i else run (seed w) (tip e w) i

theorem extent (e : Encoding) (w : Word) :
    ((attach e).data w).length = (↑(tip e w)+1-e.start w).toNat := by
  simp only [attach,List.length_ofFn]

theorem still (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem endSeed (w : Word) (t : Nat) : Rightmost (run (seed w) t) blank t := by
  have p : Rightmost (seed w) blank 0 :=
    ⟨by simp [seed,blank],fun i hi => by simp [seed,blank,hi]⟩
  simpa only [still,Int.zero_add] using p.after t

theorem below (e : Encoding) (w : Word) {i : Int} (h : i < cap e w) :
    (attach e).row w i=e.row w i := by
  rw [Encoding.row]
  dsimp only [attach]
  split
  · rename_i l
    rw [Encoding.row,if_pos l]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show e.start w + ↑(i-e.start w).toNat=i by omega,if_pos h]
  rename_i l
  simp only [List.length_ofFn] at l
  unfold tip at l
  omega

theorem above (e : Encoding) (w : Word) {i : Int} (h : cap e w ≤ i) :
    (attach e).row w i=run (seed w) (tip e w) i := by
  have u : e.start w ≤ i := by unfold cap at h;omega
  rw [Encoding.row]
  dsimp only [attach]
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show e.start w + ↑(i-e.start w).toNat=i by omega,if_neg (by omega)]
  rename_i l
  simp only [List.length_ofFn] at l
  rw [(endSeed w (tip e w)).2 i (by omega)]
  simp [blank,Period.read]

theorem endRow (e : Encoding) (w : Word) (t : Nat) :
    Rightmost (run ((attach e).row w) t) blank (↑(tip e w)+t) := by
  have p := endSeed w (tip e w)
  have d : cap e w ≤ ↑(tip e w) := by unfold tip;omega
  have q : Rightmost ((attach e).row w) blank (tip e w) :=
    ⟨by rw [above e w d];exact p.1,
     fun i hi => by rw [above e w (by omega)];exact p.2 i hi⟩
  simpa only [still] using q.after t

theorem copy (e : Encoding) (w : Word) (t : Nat) {i : Int} (h : cap e w + ↑t ≤ i) :
    run ((attach e).row w) t i = run (seed w) (tip e w+t) i := by
  rw [run_add]
  exact light_cone (fun j l _ => above e w (by omega))

variable {e : Encoding} {w v : Word} {t u : Nat}

theorem intact (h : run ((attach e).row w) t=run ((attach e).row v) u)
    (a : tip e w+t=tip e v+u)
    (k : Nat) (l : k≤2*w.length+1) (r : k≤2*v.length+1) :
    seed w (-↑k) = seed v (-↑k) := by
  apply Classical.byContradiction
  intro d
  have b : ∀ i>0,seed w i=seed v i := by intro i hi;simp [seed,hi]
  obtain ⟨j,g⟩ := exists_rightmost (fun z => d (congrFun z _)) b
  have q : -↑k ≤ j := by
    apply Int.le_of_not_gt
    exact fun m => d (g.2 _ m)
  apply (g.after (tip e w+t)).1
  let i := j+↑(tip e w+t)
  have p : cap e w + ↑t ≤ i := by unfold i tip;omega
  have s : cap e v + ↑u ≤ i := by unfold i;rw [a];unfold tip;omega
  exact (copy e w t p).symm.trans ((congrFun h i).trans ((copy e v u s).trans
    (congrArg (fun n => run (seed v) n i) a.symm)))

theorem word {w v : Word} (h : ∀k:Nat,k≤2*w.length+1 → k≤2*v.length+1 →
    seed w (-↑k) = seed v (-↑k)) : w=v := by
  have z : w.length=v.length := by
    rcases Nat.lt_trichotomy w.length v.length with l|l|l
    · have q := h (w.length+1) (by omega) (by omega)
      simp [seed,show w.length+1≤v.length by omega] at q;omega
    · exact l
    have q := h (v.length+1) (by omega) (by omega)
    simp [seed,show v.length+1≤w.length by omega] at q;omega
  apply List.ext_getElem z
  intro i hi gi
  have q := h (w.length+2+i) (by omega) (by omega)
  have get (y : Word) (k : Nat) (yk : k<y.length) (n : Nat)
      (eq : n=y.length+2+k) : seed y (-↑n)=y[k] := by
    rw [seed,if_neg (by omega),Int.neg_neg,show (↑n:Int).toNat=n by omega,if_neg (by omega),
      if_neg (by omega),show n-y.length-2=k by omega,List.getElem?_eq_getElem yk]
    rfl
  rw [get w i hi _ rfl,get v i gi _ (by omega)] at q
  exact q

theorem unique (h : run ((attach e).row w) t=run ((attach e).row v) u) :
    w=v ∧ t=u := by
  have p := endRow e w t
  rw [h] at p
  have g := p.unique (endRow e v u)
  have a : tip e w+t=tip e v+u := by omega
  have z := word (intact h a)
  rw [z] at a
  exact ⟨z,by omega⟩

end Rule30.HistoryTag
