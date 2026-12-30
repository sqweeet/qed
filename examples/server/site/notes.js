const list = document.querySelector("ul");
const input = document.querySelector("input");

const send = (method, path, body) => fetch(path, {
  method,
  headers: body ? { "Content-Type": "application/json" } : {},
  body: body && JSON.stringify(body),
});

async function show() {
  const notes = await (await fetch("/api/notes")).json();
  list.replaceChildren(...notes.map((note) => {
    const item = document.createElement("li");
    const box = Object.assign(document.createElement("input"), { type: "checkbox", checked: note.done });
    const text = Object.assign(document.createElement("span"), { textContent: note.title });
    const gone = Object.assign(document.createElement("button"), { textContent: "Delete" });
    box.setAttribute("aria-label", note.title);
    text.className = note.done ? "done" : "";
    box.onchange = () => send("PATCH", `/api/notes/${note.id}`, { done: box.checked }).then(show);
    gone.onclick = () => send("DELETE", `/api/notes/${note.id}`).then(show);
    item.append(box, text, gone);
    return item;
  }));
}

document.querySelector("form").onsubmit = async (event) => {
  event.preventDefault();
  await send("POST", "/api/notes", { title: input.value });
  input.value = "";
  show();
};

show();
