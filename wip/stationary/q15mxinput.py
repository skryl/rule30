s=open('sampled/Rule30/QuickLifetimeSampleInput.lean').read()
s=s[s.index('def Periodic'):s.index('theorem compiler')]
s=s[:s.index('theorem periodic_input')] + s[s.index('variable {k d : Nat}'):]
s=s.replace('current 24','prelude r').replace('114','168').replace('seed (w','seed r (w').replace('seed,frame,','seed,setUp,')
s=s.replace('def Periodic (k d', 'variable (r : Decade.Rail)\n\ndef Periodic (k d').replace('(r : Periodic k d)','(y : Periodic r k d)').replace('reduced r a','reduced y a').replace('←r (i-d+k)','←y (i-d+k)')
s=s.replace('(body w','(body r w').replace('=body w','=body r w').replace('(encoding k d','(encoding r k d')
s=s.replace('private theorem reduced','variable {r}\n\nprivate theorem reduced').replace('def size','variable (r)\n\ndef size')
s=s.replace('theorem layout','variable {r}\n\ntheorem layout')
s='''import Rule30.QuickMixerPair

/-!
A fixed encoding for each finite cyclic program. Its two tails are
independent of all three input bits and the whole suffix.
-/
namespace Rule30.Quick.Seven.Mixer
open Jump (saved)

''' +s + '''theorem compiler {p : Tape} {n : Nat} (h : ∀ i, p (i+(n+1))=p i) :
    ∃ e : Encoding, ∀ (a b c : Bool) (w : List Bool),
      let z := e.row (a::b::c::w)
      z=seed (rail p n 0) a b c (saved w) ∧ Execution p z ∧ value z 0=a := by
  obtain ⟨k,d,q,_,y⟩ := periodic p n
  change Periodic (rail p n 0) k d at y
  refine ⟨encoding (rail p n 0) k d q,?_⟩
  intro a b c w
  dsimp only
  rw [layout y q]
  have s := (loaded a b c (saved w)).1
  exact ⟨rfl,execute (wired h) s,(start _ s).2.2.1⟩

theorem alarm : ∃ e : Encoding, ∀ (a b c : Bool) (w : List Bool),
    let z := e.row (a::b::c::w)
    z=seed (rail watch 1 0) a b c (saved w) ∧ Test z a b c ∧
    (∀ t, (mark false).fires (run z t) ↔ ∃ k, t=101+108*k ∧ Heard z k) := by
  obtain ⟨e,g⟩ := compiler (n:=1) period
  refine ⟨e,?_⟩
  intro a b c w
  obtain ⟨q,h,_⟩ := g a b c w
  refine ⟨q,?_,h.alarm⟩
  dsimp only
  rw [q]
  exact test (wired (n:=1) period) _ _ _ _

end Rule30.Quick.Seven.Mixer
'''
open('mixer/Rule30/QuickMixerInput.lean','w').write(s)
