s=open('phase/Rule30/Quad/WatchTry.lean').read()
s=s.replace('def stamp := 0x21cd776c','''def stamp (late : Bool) := if late then 0x21cd776c else 0x8450470e
def moment (late : Bool) := if late then 811 else 0
def bits (late : Bool) := if late then secondBits >>> 2237 else initialBits >>> 4507''')
s=s.replace('def matchesAt (u off : Nat) := ((u >>> off) &&& mask) == stamp','def matchesAt (late : Bool) (u off : Nat) := ((u >>> off) &&& mask) == stamp late')
s=s.replace('def scan :','def scan (late : Bool) :').replace('matchesAt u off == (t==811)','matchesAt late u off == (t==moment late)').replace('    scan n (t+1)','    scan late n (t+1)')
s=s.replace('private theorem checked : scan 2270 0 4507 initialBits=true := by decide +kernel','private theorem checked : ∀ late : Bool, scan late 2270 0 4507 initialBits=true := by decide +kernel')
s=s.replace('private theorem scan_ok {','private theorem scan_ok {late : Bool} {').replace('h : scan n t off','h : scan late n t off').replace('matchesAt (evolve','matchesAt late (evolve').replace('t+i=811','t+i=moment late')
s=s.replace('def image (b : Bool) := join 1 2303 (secondBits >>> 2237) b.toNat','def image (late b : Bool) := join 1 2303 (bits late) b.toNat')
s=s.replace('def watch (b : Bool)','def watch (late b : Bool)').replace('variable {x : Row} {b : Bool}','variable {x : Row} {late b : Bool}').replace('(image b)','(image late b)').replace('(watch b)','(watch late b)')
i=s.index('theorem home')
j=s.index('  constructor',i)
s=s[:i]+'''theorem home (late : Bool) (h : if late then Ready x 0 far near 0 else Ready x 0 near far 0)
    (b : Bool) : (watch late b).fires x ↔ x 1=b := by
  rw [triggered]
  have u : Has x (-2302) 2303 (bits late) := by
    intro i hi
    cases late with
    | false =>
      have z := primary.strip (show Ready x 0 near far 0 from h)
      rw [bits,if_neg (by decide),Nat.testBit_shiftRight,z _ (by omega)]
      congr 1
      omega
    | true =>
      have z := secondary.strip (show Ready x 0 far near 0 from h)
      rw [bits,if_pos rfl,Nat.testBit_shiftRight,z _ (by omega)]
      congr 1
      omega
'''+s[j:]
s=s.replace('private theorem stamp_bit (b : Bool)','private theorem stamp_bit (late b : Bool)').replace('=stamp.testBit i','= (stamp late).testBit i').replace('(x:=secondBits >>> 2237)','(x:=bits late)').replace('∀ j : Fin 32, (secondBits >>> 2237).testBit j.val=stamp.testBit j.val','∀ u : Bool, ∀ j : Fin 32, (bits u).testBit j.val=(stamp u).testBit j.val').replace('e.trans (a ⟨_,hi⟩)','e.trans (a late ⟨_,hi⟩)')
s=s.replace(' : t=811 := by',' : t=moment late := by').replace('←stamp_bit b','←stamp_bit late b').replace('show stamp<2^32 by decide','show stamp late<2^32 by cases late <;> decide').replace('scan_ok checked','scan_ok (checked late)')
s=s[:s.index('def result')]+'''theorem one (h : Ready x 0 near far 0) (late b : Bool) (t : Nat) (ht : t<2270) :
    (watch late b).fires (run x t) ↔ t=moment late ∧ run x t 1=b := by
  have r : if late then Ready (run x (moment late)) 0 far near 0
      else Ready (run x (moment late)) 0 near far 0 := by
    cases late
    · exact h
    exact h.commit.1
  constructor
  · intro e
    have z := lock h ht e
    rw [z] at e ⊢
    exact ⟨rfl,(home _ r b).mp e⟩
  rintro ⟨rfl,u⟩
  exact (home _ r b).mpr u

theorem timed (h : Ready x 0 near far 0) (late b : Bool) (t : Nat) :
    (watch late b).fires (run x t) ↔ t%2270=moment late ∧ run x t 1=b := by
  have z : Ready (run x (t/2270*2270)) 0 near far 0 := by
    have u := h.all (t/2270)
    rw [show origin 0 0 (t/2270)=0 by simp [origin]] at u
    exact u
  have y := one z late b (t%2270) (by omega)
  rwa [←run_add,show t/2270*2270+t%2270=t by omega] at y

theorem first (p q a b c : Bool) (t : Nat) (ht : t<2270) :
    (watch true c).fires (run (start p q a b) t) ↔ t=811 ∧ nor p q=c := by
  have h := launch p q a b
  rw [one h.control true c t ht,show moment true=811 by rfl]
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨rfl,h.returned.symm.trans e⟩
  rintro ⟨rfl,e⟩
  exact ⟨rfl,h.returned.trans e⟩

theorem selected (p q a b r : Bool) :
    let c := nor p q
    (watch c r).fires (run (start p q a b) (2270+moment c)) ↔
      r=(!(if c then b else a)) := by
  dsimp only
  have h := launch p q a b
  have g := (autonomous p q a b).read
  rw [timed h.control]
  cases e : nor p q
  · rw [e,choice,if_neg (by decide)] at g
    have u := g.2.2.2.1
    rw [snapshot,←run_add] at u
    change run (start p q a b) (2270+moment false) 1=(!a) at u
    rw [u,if_neg (by decide),and_iff_right (by decide)]
    exact eq_comm
  rw [e,choice,if_pos rfl] at g
  have u := g.2.2.2.2.1
  rw [snapshot,←run_add] at u
  change run (start p q a b) (2270+moment true) 1=(!b) at u
  rw [u,if_pos rfl,and_iff_right (by decide)]
  exact eq_comm

end Rule30.Quad.Shuttle.Mux
'''
open('phase/Rule30/Quad/ShuttleWatch.lean','w').write(s)
