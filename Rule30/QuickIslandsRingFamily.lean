import Rule30.QuickIslandsRingSimulation
import Rule30.QuickIslandsRingPair

/-! The pair 11 generates two tests and two shifts. Both
tests fail and the two shifts cancel. Ending instead in 10
activates the next generation and every later generation. -/
namespace Rule30.Quick.Islands.Ring.Tag

def packet (b : Bool) : Tape := [true,b,false,false,false,false]

def sample : Nat → Bool → Tape
  | 0,b => packet b
  | n+1,b => packet true++sample n b

def safe (w : Tape) := ∀ i<w.length,i%6=5 → w[i]?≠some true

theorem safe_append {u w : Tape} (a : safe u) (b : safe w) (m : u.length%6=0) :
    safe (u++w) := by
  intro i l h
  rw [List.length_append] at l
  by_cases e : i<u.length
  · rw [List.getElem?_append_left e]
    exact a _ e h
  rw [List.getElem?_append_right (by omega)]
  exact b _ (by omega) (by omega)

theorem safe_block (b : Bool) : safe (packet b) ∧ safe (payload (packet b)) := by
  have p : ∀ b : Bool, ∀ i : Fin 18,i.val%6=5 →
      (packet b)[i.val]?≠some true ∧ (payload (packet b))[i.val]?≠some true := by
    decide +kernel
  have a : (packet b).length=6 := rfl
  have c : (payload (packet b)).length≤18 := by cases b <;> decide +kernel
  exact ⟨fun i l h => (p b ⟨i,by omega⟩ h).1,fun i l h => (p b ⟨i,by omega⟩ h).2⟩

theorem add_packet (w : Tape) :
    payload (packet true++w)=payload (packet true)++payload w := by
  have h (n : Nat) (s : Tape) : generated (6+n) s=generated n s := by
    induction s generalizing n with
    | nil => rfl
    | cons b s ih =>
      rw [generated,generated,Nat.add_assoc,ih,show (6+n)%6=n%6 by omega]
  rw [payload,concat]
  exact congrArg _ (h 0 w)

theorem profile (n : Nat) (b : Bool) :
    let w := sample n b
    w.length=6*(n+1) ∧ mass w=2*n+1+b.toNat ∧
    (payload w).length=18*n+9+9*b.toNat ∧ safe w ∧ safe (payload w) := by
  induction n with
  | zero =>
    exact ⟨rfl,by cases b <;> rfl,by cases b <;> rfl,safe_block b⟩
  | succ n ih =>
    obtain ⟨l,m,r,a,c⟩ := ih
    dsimp only
    rw [sample,List.length_append,mass_add,add_packet,List.length_append,l,m,r,
      show (packet true).length=6 by rfl,show mass (packet true)=2 by rfl,
      show (payload (packet true)).length=18 by rfl]
    exact ⟨by omega,by omega,by omega,safe_append (safe_block true).1 a rfl,
      safe_append (safe_block true).2 c rfl⟩

theorem polarity (n : Nat) (b : Bool) : Steady (sample n b) ↔ b=false := by
  obtain ⟨l,m,r,_⟩ := profile n b
  rw [Steady,final,l,m,r]
  cases b <;> simp <;> omega

theorem alive (n : Nat) (b : Bool) (j : Nat) : ¬CTS.halted (source (sample n b) j) :=
  productive (by rw [(profile n b).2.1];omega) _

theorem no_initial (n : Nat) (b : Bool) (i : Nat) :
    ¬Direct (sample n b) i ∧ ¬Later (sample n b) i := by
  obtain ⟨l,_,_,a,c⟩ := profile n b
  constructor
  · rintro ⟨u,h,m⟩
    exact a i u h ((bit_iff _ _).mp m)
  intro h
  have q := (middle _ _ (inside h.1 h.2.1)).mpr ⟨i,h,rfl⟩
  obtain ⟨z,e⟩ := (second _ _ (inside h.1 h.2.1)).mp q
  exact c _ (inside h.1 h.2.1) (by omega) e

theorem all_marks (n : Nat) (b : Bool) (j : Nat) :
    target.marked (source (sample n b) j) ↔
      b=false ∧ ∃ k,j=final (sample n b)+2+6*k := by
  rw [classified]
  constructor
  · rintro (m|⟨i,m,_⟩|⟨k,g,u,rfl⟩)
    · exact False.elim ((no_initial n b j).1 m)
    · exact False.elim ((no_initial n b i).2 m)
    exact ⟨(polarity _ _).mp g,k/6,by omega⟩
  rintro ⟨h,k,rfl⟩
  exact .inr (.inr ⟨2+6*k,(polarity _ _).mpr h,by omega,by omega⟩)

theorem all_reports (n : Nat) (b : Bool) (t : Nat) :
    watch.fires (run (start (sample n b)) t) ↔
      b=false ∧ ∃ r,signal r ∧ t=cutoff (sample n b)+r := by
  rw [observe]
  constructor
  · rintro (⟨i,m,_⟩|⟨i,m,_⟩|⟨r,g,u,rfl⟩)
    · exact False.elim ((no_initial n b i).1 m)
    · exact False.elim ((no_initial n b i).2 m)
    exact ⟨(polarity _ _).mp g,r,u,rfl⟩
  rintro ⟨h,r,u,rfl⟩
  exact .inr (.inr ⟨r,(polarity _ _).mpr h,u,rfl⟩)

end Rule30.Quick.Islands.Ring.Tag
