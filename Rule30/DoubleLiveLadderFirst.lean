import Rule30.DoubleLiveLadderWalk

/-!
Recover both registers at all fixed checkpoints before the moving
handoff. Missing B and C beads give two independent counts. At the
port only the residual alternating B train is needed. Consequently
the first moving gate needs no supplied mass or earlier register.
-/
namespace Rule30.Two.Ladder
open Double.Live (level_b level_c)
open LiveCycle (delay Front)

def missing (x : Row) (d step fuel : Nat) :=
  Odometer.first (fun u => run x (d+step*u) 0) fuel

def first (x : Row) (fuel : Nat) : Config PC :=
  let bead := fun d => missing x d 64 fuel
  let pair := fun d => missing x d 128 fuel
  match Transfer.control x with
  | .drain => let a := bead 121; ⟨.drain,a,bead 59-2*a-3⟩
  | .addY => let a := bead 184; ⟨.addY,a,bead 58-2*a-5⟩
  | .back b => let a := bead 121; let e := b.toNat
               ⟨.back b,2*pair (55+64*e)+e-2*a-2,a⟩
  | .addX b => let a := bead 184; let e := b.toNat
               ⟨.addX b,2*pair (54+64*e)+e-2*a-4,a⟩
  | .grow => ⟨.boost,2*pair 62-1,0⟩
  | .stop => ⟨.stop,2*pair 126,0⟩

variable {x : Row} {i j t d k f : Nat}

private theorem found {s : Nat} (l : k≤f)
    (h : ∀ u≤k, run x (d+s*u) 0=decide (u=k)) : missing x d s f=k := by
  let g (u : Nat) := run x (d+s*u) 0
  let a := missing x d s f
  obtain ⟨_,v,w⟩ := Odometer.first_spec g f
  by_cases p : k<a
  · have e : g k=false := v k p
    rw [show g k=decide (k=k) from h _ (by omega),decide_eq_true rfl] at e
    contradiction
  by_cases p' : a=k
  · exact p'
  have e : g a=false := (h a (by omega)).trans (decide_eq_false p')
  have b : a=f := w e
  omega

private theorem head_count (a : t+(d+64*k)=64*(i+1)+57) (l : k≤f) :
    missing (run (install i j) t) d 64 f=k := by
  apply found l
  intro u b
  let r := (t+(d+64*u))/64
  have e : t+(d+64*u)=64*r+57 := by unfold r;omega
  rw [←run_add,e,emit,line,if_pos (by unfold endTime;omega),level_b,
    Transfer.first_drain _ _ _ (by omega)]
  by_cases v : u=k
  · rw [decide_eq_true v,decide_eq_false (by omega)];rfl
  rw [decide_eq_false v,decide_eq_true (by omega)];rfl

private theorem tail_count (a : t+(d+64*k)=64*(Transfer.last i j+1)+59) (l : k≤f) :
    missing (run (install i j) t) d 64 f=k := by
  apply found l
  intro u b
  let r := (t+(d+64*u))/64
  have e : t+(d+64*u)=64*r+59 := by unfold r;omega
  rw [←run_add,e,emit,line,if_pos (by unfold endTime;unfold Transfer.last at a;omega),
    level_c,Transfer.second_at]
  by_cases v : u=k
  · rw [decide_eq_true v,decide_eq_false (by omega)];rfl
  rw [decide_eq_false v,decide_eq_true (by omega)];rfl

private theorem pair_count (a : t+(d+128*k)=64*(i+2+2*(i+j+1))+57)
    (g : 64*(i+2)≤t+d) (l : k≤f) :
    missing (run (install i j) t) d 128 f=k := by
  apply found l
  intro u b
  let r := 2*(i+j+1)-2*(k-u)
  have e : t+(d+128*u)=64*(i+2+r)+57 := by unfold r;omega
  rw [←run_add,e,emit,line,if_pos (by unfold endTime;omega),level_b,Transfer.first_back]
  by_cases v : u=k
  · rw [decide_eq_true v,decide_eq_false (by omega)];rfl
  rw [decide_eq_false v,decide_eq_true (by unfold r;omega)];rfl

private theorem label {s : Config Transfer.PC}
    (h : Transfer.Rel s (run (Transfer.install i j) t)) (l : t≤delay i j) :
    Transfer.control (run (install i j) t)=s.pc := by
  have g : Front s (run (baseline i j) t) := .carry (original i j) (Transfer.initial i j) h
  rw [←g.label,Transfer.control,Transfer.control,
    retained _ _ _ _ (by unfold endTime;unfold delay Transfer.last at l;omega),
    retained _ _ _ _ (by unfold endTime;unfold delay Transfer.last at l;omega),
    retained _ _ _ _ (by unfold endTime;unfold delay Transfer.last at l;omega),
    retained _ _ _ _ (by unfold endTime;unfold delay Transfer.last at l;omega)]

theorem drain (a : k≤i) (l : 2*i+j+3-k≤f) :
    first (run (install i j) (64*k)) f=⟨.drain,i-k,j+k⟩ := by
  rw [first,label (Transfer.Rel.drain i j k a) (by unfold delay Transfer.last;omega)]
  dsimp only
  rw [head_count (k:=i-k) (by omega) (by omega),
    tail_count (k:=2*i+j+3-k) (by unfold Transfer.last;omega) l]
  congr 1;omega

theorem addY (a : k<i) (l : 2*i+j+3-k≤f) :
    first (run (install i j) (64*k+1)) f=⟨.addY,i-k-1,j+k⟩ := by
  have e := Transfer.Rel.addY i j k a
  rw [Transfer.launch,←run_add] at e
  rw [first,label e (by unfold delay Transfer.last;omega)]
  dsimp only
  rw [head_count (k:=i-k-1) (by omega) (by omega),
    tail_count (k:=2*i+j+3-k) (by unfold Transfer.last;omega) l]
  congr 1;omega

private theorem parity (n : Nat) : (Transfer.odd n).toNat=n%2 := by
  by_cases a : n%2=1
  · simp [Transfer.odd,a]
  simp [Transfer.odd,decide_eq_false a];omega

theorem back (a : k≤i+j) (l : i+j+1≤f) :
    first (run (install i j) (64*(i+2+k)+2)) f=⟨.back (Transfer.odd k),k,i+j-k⟩ := by
  have e := Transfer.Rel.back i j k a
  rw [Transfer.launch,←run_add] at e
  rw [first,label e (by unfold delay Transfer.last;omega)]
  dsimp only
  rw [parity,tail_count (k:=i+j-k) (by unfold Transfer.last;omega) (by omega),
    pair_count (k:=i+j+1-(k+1)/2) (by omega) (by omega) (by omega)]
  congr 1;omega

theorem addX (a : k<i+j) (l : i+j+1≤f) :
    first (run (install i j) (64*(i+2+k)+3)) f=⟨.addX (Transfer.odd k),k,i+j-k-1⟩ := by
  have e := Transfer.Rel.addX i j k a
  rw [Transfer.launch,←run_add] at e
  rw [first,label e (by unfold delay Transfer.last;omega)]
  dsimp only
  rw [parity,tail_count (k:=i+j-k-1) (by unfold Transfer.last;omega) (by omega),
    pair_count (k:=i+j+1-(k+1)/2) (by omega) (by omega) (by omega)]
  congr 1;omega

theorem port (l : (i+j+1)/2≤f) :
    first (run (install i j) (delay i j)) f=
      ⟨if Transfer.odd (i+j) then .boost else .stop,i+j,0⟩ := by
  rw [first,terminal]
  by_cases h : (i+j)%2=1
  · rw [if_pos (show Transfer.odd (i+j)=true from decide_eq_true h),
      if_pos (show Transfer.odd (i+j)=true from decide_eq_true h)]
    dsimp only
    rw [pair_count (k:=(i+j+1)/2) (by unfold delay Transfer.last;omega)
      (by unfold delay Transfer.last;omega) l]
    congr 1;omega
  have z : Transfer.odd (i+j)=false := decide_eq_false h
  simp only [z,Bool.false_eq_true,if_false]
  rw [pair_count (k:=(i+j+1)/2) (by unfold delay Transfer.last;omega)
    (by unfold delay Transfer.last;omega) l]
  congr 1;omega

end Rule30.Two.Ladder
