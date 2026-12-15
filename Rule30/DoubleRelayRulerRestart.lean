import Rule30.DoubleRelayRulerChart

/-!
A restart is an interpretation of the current row, with no edits.
Every subsequent instruction, non-instruction tick, and register
amount agrees with an ordinary execution on the corresponding
fresh inputs. The first two-counter comparison has already finished.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up span parity result branch Prefix Chain PC table checkpoint pass
  ListStep find code earlier lane)
open Choice (board center)
open Choice.Index (tag)
open Feedback.Wall

variable {r z : Row} {n w d j b : Nat} {u : Bool} {a : Stage}

private theorem shown {m t : Nat} {p q : Config PC} {xs : ListStep}
    (v : Ready r n w a u d) (h : Chain a u m p xs) (l : find t xs=some q) :
    View q (run (board r n d) t) := by
  induction h with
  | move _ _ _ _ more ih =>
    rw [find] at l
    split at l
    · rename_i e;subst t
      have h0 := Option.some.inj l;subst q
      exact View.point v more
    exact ih l
  | _ => contradiction

theorem Stream.test (v : Stream (2*w) d u z) (p : 0<w) :
    let c := center (2*w) d
    let g := u ^^ parity w
    View ((Stage.entry w).source g) z ∧ View (branch w g) (run z 4) ∧
    run z 4 (c+72)=g ∧ run z 4 (c+74)=g := by
  obtain ⟨r,a,rfl⟩ := v.ready p
  have h := RelayBits.entry_test w p (u ^^ parity w)
  rw [checkpoint,if_neg (by decide)] at h
  have t := a.tape.at4
  rw [entry _ p,Bool.xor_false] at t
  exact ⟨a.view,shown a (table _ _) h,t.2,t.1⟩

def visit (x y : Nat) (g : Bool) (j : Nat) := run (rowAt x y g (2*j)) 4

theorem shared (x y : Nat) (g : Bool) (h : w≤gap x y) (q : Prefix w j)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let z := visit x y g j
    let c := center (2*j) (padding x y)
    let f := lane x y g j
    currentAs z b w=some (branch j f) ∧ View (branch j f) z ∧ z (c+72)=f ∧ z (c+74)=f := by
  have p := q.bounds
  have a := shifted x y g h (by omega) (n:=2*j) (by omega) (t:=4) (by omega) (by omega) hb
  dsimp only at a
  rw [begins q,Stage.entry_group j p.1,RelayBits.entry_test j p.1] at a
  have v := stream x y g (by omega) (2*j) (by omega)
  exact ⟨a,(v.test p.1).2⟩

theorem ordinary (x y : Nat) (g : Bool) (p : 0<gap x y) (s : n≤2*gap x y)
    {t : Nat} (l : t≤1040*n+8) (m : t<1040)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := Stage.locate (gap x y) n
    current (run (rowAt x y g n) t) b=checkpoint a (result x y g ^^ parity a.magnitude) t := by
  obtain ⟨v,q,h⟩ := identify _ _ p s
  have r : Stage.Later (Stage.locate (gap x y) n) := by
    intro i j e;rw [e,Stage.raw] at q;contradiction
  obtain ⟨z,a,f,w⟩ := arrive v r g
  rw [pass,h] at f w
  rw [h] at a
  have e : RelayTrack.Matches mask (up x y) (up y x) g (1040*(slots x y-n)+t)
      (run (rowAt x y g n) t) := by rw [rowAt,← run_add];exact fun _ _ => rfl
  have j : n≤slots x y := by rw [RelayBits.upper,span];omega
  rw [observed e m (by omega) (by omega),show slots x y-(slots x y-n)=n by omega,rowAt,w]
  exact a.located f _ l m

/-- From any restart onward, equality at every individual physical tick
with the ordinary unedited run on the corresponding word input. -/
theorem suffix (x y : Nat) (g : Bool) (s : Nat → Bool) (m : Nat)
    (h : code s m≤gap x y) (q : result x y g=s 0)
    {t b' : Nat} (l : n≤2*code s m) (e : t≤1040*n+8) (k : t<1040)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b)
    (hb' : tag (extent (RelayBits.x s m 0) (RelayBits.y s m 0))+
      ↑(1040*slots (RelayBits.x s m 0) (RelayBits.y s m 0)+8:Nat)≤b') :
    let i := RelayBits.x s m 0
    let j := RelayBits.y s m 0
    currentAs (run (rowAt x y g n) t) b (code s m)=
      current (run (rowAt i j g n) t) b' := by
  have u := RelayBits.positive s m
  have v := ordinary (RelayBits.x s m 0) (RelayBits.y s m 0) g
    (by rw [RelayBits.difference];exact u) (by rw [RelayBits.difference];exact l) e k hb'
  dsimp only at v ⊢
  rw [RelayBits.difference,RelayBits.outcome] at v
  rw [shifted x y g h u l e k hb,q,v]

theorem prescribed (x y : Nat) (g : Bool) (s : Nat → Bool) (m : Nat)
    (h : code s m≤gap x y) (q : result x y g=s 0)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    (∀ i≤m, let j := code s i
            let z := visit x y g j
            let c := center (2*j) (padding x y)
            currentAs z b (code s m)=some (branch j (s i)) ∧
            View (branch j (s i)) z ∧ z (c+72)=s i ∧ z (c+74)=s i) ∧
    (∀ t, detector.fires (run (install x y g) t) ↔ t=13*extent x y+4 ∧ s 0=false) := by
  constructor
  · intro i l
    have a := shared x y g h (earlier _ _ _ l) hb
    have f : lane x y g (code s i)=s i := by
      rw [lane,q,RelayBits.parity_code]
      cases s i <;> cases s 0 <;> rfl
    rw [f] at a;exact a
  intro t;rw [← launch,pulse,q]

theorem power (n : Nat) : parity (2^n)=false := by
  induction n with
  | zero => exact RelayBits.one
  | succ n ih => rw [Nat.pow_succ,Nat.mul_comm,RelayBits.even,ih]

def left (n : Nat) (u : Bool) := if u then 2^(n+1) else 0
def right (n : Nat) (u : Bool) := if u then 0 else 2^(n+1)

theorem library (n : Nat) (u g : Bool)
    (hb : tag (extent (left n u) (right n u))+
      ↑(1040*slots (left n u) (right n u)+8:Nat)≤b) :
    let x := left n u
    let y := right n u
    ∀ (s : Nat → Bool) (m : Nat), m≤n → s 0=u → ∀ i≤m,
      let j := code s i
      let z := visit x y g j
      let c := center (2*j) (padding x y)
      currentAs z b (code s m)=some (branch j (s i)) ∧
      View (branch j (s i)) z ∧ z (c+72)=s i ∧ z (c+74)=s i := by
  intro x y s m l v
  have pos : 0<2^(n+1) := Nat.pow_pos (by decide)
  have a : gap x y=2^(n+1) := by unfold x y left right gap;split <;> omega
  have h : code s m≤gap x y := by
    rw [a];exact Nat.le_trans (Nat.le_of_lt (RelayBits.width s m).2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have q : result x y g=s 0 := by
    rw [result,Stage.final,Stage.side,Stage.magnitude,a,power,v]
    unfold x y left right
    cases u <;> simp [pos,show 2^(n+1)≠0 by omega,show 0≠2^(n+1) by omega]
  exact (prescribed x y g s m h q hb).1

end Rule30.Two.RelayRuler
