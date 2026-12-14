import Rule30.ForwardMuxGate

/-!
The predecessor wrote a fresh first-pair bit. Here it governs the
new choice in phases 0, 1 and 2. Phase 3 uses it as the enable
for one branch. The comparison copies flip just this bit at the
write, with every other physical cell unchanged.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through flipSite)

def Phase.fresh (p : Phase) := p == .p0
def Phase.site (p : Phase) := if p.fresh then 49 else 50
def Pair.both (w : Pair) : Pair := ⟨!w.left,!w.right⟩
def Word.edit (w : Word) (p : Phase) : Word := ⟨w.first.write p.fresh true,w.second⟩

theorem Phase.written (p : Phase) : p.next.fresh=p.choose := by cases p <;> decide

theorem Word.normal (w : Word) (p : Phase) :
    let u := w.next p
    let q := w.address p
    u.first.get p.choose=(!w.first.get p.choose) ∧
    u.first.get (!p.choose)=w.first.get (!p.choose) ∧
    u.second.get q=(w.second.get q ^^ w.enable p) ∧
    u.second.get (!q)=w.second.get (!q) := by
  obtain ⟨e,f⟩ := w.first.select p.choose true
  rw [Bool.xor_true] at e
  exact ⟨e,f,w.second.select _ _⟩

private theorem cases_control (p : Phase) : ∀ l r z d : Bool,
    let w := Word.mk ⟨l,r⟩ ⟨z,d⟩
    let v := w.edit p
    v.first.delay p≠w.first.delay p ∧
    (p≠.p3 → v.address p=(!w.address p)) ∧
    (p=.p1 ∨ p=.p2 → (v.next p).second=(w.next p).second.both) ∧
    (p=.p3 → (v.next p).second.right=((w.next p).second.right ^^ !l)) := by
  cases p <;> decide +kernel

variable {x : Tape} {p : Phase}

theorem Anchor.fresh (h : Anchor p x) :
    Anchor p (flipSite x p.site) ∧ read (flipSite x p.site)=(read x).edit p := by
  have z : 48<p.site := by cases p <;> decide
  refine ⟨fun i e => (ForwardWall.earlier x z i e).trans (h i e),?_⟩
  cases t : p.fresh <;> simp [read,flipSite,Phase.site,t,Word.edit,Pair.write]

theorem Anchor.comparison (h : Anchor p x) :
    let y := flipSite x p.site
    let v := read (steps x p.duration)
    let u := read (steps y p.duration)
    gap p y≠gap p x ∧
    (p≠.p3 → (read y).address p=(!(read x).address p)) ∧
    (p=.p1 ∨ p=.p2 → u.second=v.second.both) ∧
    (p=.p3 → u.second.right=(v.second.right ^^ !x 49)) := by
  obtain ⟨a,r⟩ := h.fresh
  dsimp only [gap]
  rw [h.step.2,a.step.2,r]
  exact cases_control p (x 49) (x 50) (x 51) (x 53)

theorem Anchor.two (h : Anchor p x) :
    let v := read x
    let y := steps x p.duration
    let u := read y
    let z := read (steps y p.next.duration)
    u.first.get p.next.fresh=(!v.first.get p.next.fresh) ∧
    u.first.get (!p.next.fresh)=v.first.get (!p.next.fresh) ∧
    z.second.get (u.address p.next)=(u.second.get (u.address p.next) ^^ u.enable p.next) ∧
    z.second.get (!u.address p.next)=u.second.get (!u.address p.next) := by
  have a := (read x).normal p
  have b := (read (steps x p.duration)).normal p.next
  dsimp only
  rw [p.written,h.step.1.step.2]
  exact ⟨by rw [h.step.2];exact a.1,by rw [h.step.2];exact a.2.1,b.2.2⟩

end Rule30.ForwardMux
